import Target
import ExactSmall
import ConditionalRefutation
import OrderedEdges

open StarGroups

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro good
  let m : ℕ := 2480237393
  let e := ExactSmall.witnessE
  have hgood := good m (by decide) (edgeSet e) (admissible e)
  apply ConditionalRefutation.no_color_of_tail e
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    27 (by norm_num) ?_ ExactSmall.actual_tail hgood
  norm_num
