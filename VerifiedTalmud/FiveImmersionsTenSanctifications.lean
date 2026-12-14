import VerifiedTalmud.Catalog
/-! 32a:9–10. The flags mark putting garments on and taking them off. “That he put on” compares removing to donning, so each requires sanctifying hands and feet. Rabbi Yehuda counts five immersions and ten sanctifications, two sanctifications for each immersion, one at removing and one at donning. -/
namespace Talmud.FiveImmersionsTenSanctifications
open Catalog

def paragraph9 : List String := ["אי", "מה", "להלן", "קידוש", "אחד", "אף", "כאן", "קידוש", "אחד", "ת\"ל", "(ויקרא", "טז,", "כג)", "ובא", "אהרן", "אל", "אהל", "מועד", "ופשט", "את", "בגדי", "הבד", "אשר", "לבש", "מה", "ת\"ל", "אשר", "לבש", "כלום", "אדם", "פושט", "אלא", "מה", "שלבש", "אלא", "להקיש", "פשיטה", "ללבישה", "מה", "לבישה", "טעון", "קידוש", "אף", "פשיטה", "טעון", "קידוש"]
def paragraph10 : List String := ["א\"ר", "יהודה", "מנין", "לחמש", "טבילות", "ועשרה", "קידושין", "שטובל", "כהן", "גדול", "ומקדש", "בו", "ביום", "תלמוד", "לומר", "ובא", "אהרן", "אל", "אהל", "מועד", "ורחץ", "את", "בשרו", "במים", "במקום", "קדוש", "הא", "למדת", "שכל", "המשנה", "מעבודה", "לעבודה", "טעון", "טבילה", "אשכחן", "מבגדי", "לבן", "לבגדי", "זהב", "מבגדי", "זהב", "לבגדי", "לבן", "מנין"]

def words : List String := paragraph9 ++ paragraph10
abbrev needsSanctification (donning removing : Bool) := donning || removing
abbrev sanctifications (immersions : Nat) : Nat := 2 * immersions

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 3 = ["להקיש", "פשיטה", "ללבישה"]) ∧
    (needsSanctification false true = true ∧ needsSanctification true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 5 = ["מנין", "לחמש", "טבילות", "ועשרה", "קידושין"]) ∧
    (sanctifications 5 = 10 ∧ sanctifications (n + 1) = sanctifications n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold sanctifications
  omega

end Talmud.FiveImmersionsTenSanctifications
