import VerifiedTalmud.Catalog
/-! 33a:12–13. The flags mark a Festival and a firstborn offering; skinning from the feet is forbidden in either case. Rav Ḥisda: Beit Shammai, who forbid feeding a firstborn to menstruating women. For Beit Hillel a blemished firstborn may be fed to the impure. The flags mark Beit Shammai’s view and a blemished animal. -/
namespace Talmud.SkinningFirstbornFromTheFeet
open Catalog

def paragraph12 : List String := ["ת\"ר", "אין", "מרגילין", "ביום", "טוב", "כיוצא", "בו", "אין", "מרגילין", "בבכור", "ולא", "בפסולי", "המוקדשין"]
def paragraph13 : List String := ["בשלמא", "יום", "טוב", "דקא", "טרח", "טירחא", "דלא", "חזי", "ליה", "אלא", "בכור", "מאן", "תנא", "אמר", "רב", "חסדא", "בית", "שמאי", "היא", "דאמר", "אין", "מאכילין", "אותו", "לנדות"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayFlay (festival firstborn : Bool) := !festival && !firstborn
abbrev feedsImpure (shammai blemished : Bool) := !shammai && blemished

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 26).take 4 = ["אמר", "רב", "חסדא", "בית"]) else
  false

theorem textualCase (f b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 4 = ["אין", "מרגילין", "ביום", "טוב"]) ∧
    (mayFlay f b = true ↔ f = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 29).take 8 = ["בית", "שמאי", "היא", "דאמר", "אין", "מאכילין", "אותו", "לנדות"]) ∧
    (feedsImpure true m = false ∧ (feedsImpure s m = true ↔ s = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.SkinningFirstbornFromTheFeet
