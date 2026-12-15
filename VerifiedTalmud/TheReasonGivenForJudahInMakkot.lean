import VerifiedTalmud.Catalog
/-! 2:6:14. Read the prefixed title together with the local spelling of Rebbi Jehudah’s name. Preserve the causal particle and the Hebrew reference to the heart in the answer. -/
namespace Talmud.TheReasonGivenForJudahInMakkot
open Catalog

def words : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "יוּדָה.", "כִּי", "יֵחַם", "לְבָבוֹ."]

abbrev question := words.take 4
abbrev reason := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דְרִבִּי", "יוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["מַה", "טַעֲמָא", "דְרִבִּי", "יוּדָה."]) ∧
    (question.take 2 = ["מַה","טַעֲמָא"] ∧ question.drop 2 = ["דְרִבִּי","יוּדָה."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["כִּי", "יֵחַם", "לְבָבוֹ."]) ∧
    (reason.head? = some "כִּי" ∧ reason.tail = ["יֵחַם","לְבָבוֹ."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReasonGivenForJudahInMakkot
