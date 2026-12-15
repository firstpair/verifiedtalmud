import VerifiedTalmud.Catalog
/-! 61b:14. Numbers are values of the grain the stack would hold and of the vessels. Rabbi Yehuda (ר״י, settled by the mishna’s dispute with the Rabbis) makes him pay for everything inside. Only for a stack of wheat or barley, viewing the place of the vessels as if it were full of grain. -/
namespace Talmud.BurningStackWithVesselsInside
open Catalog

def words : List String := ["תנו", "רבנן", "המדליק", "את", "הגדיש", "והיו", "בו", "כלים", "ודלקו", "ר\"י", "אומר", "משלם", "כל", "מה", "שהיה", "בתוכו", "וחכמים", "אומרים", "אינו", "משלם", "אלא", "גדיש", "של", "חטין", "או", "גדיש", "של", "שעורין", "ורואין", "מקום", "כלים", "כאילו", "הוא", "מלא", "תבואה"]

abbrev pays (yehudaView : Bool) (grain vessels : Nat) : Nat := if yehudaView then grain + vessels else grain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["ר\"י"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 7 = ["ר\"י", "אומר", "משלם", "כל", "מה", "שהיה", "בתוכו"]) ∧
    (pays true 100 40 = 140) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 7 = ["ורואין", "מקום", "כלים", "כאילו", "הוא", "מלא", "תבואה"]) ∧
    (pays false 100 40 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningStackWithVesselsInside
