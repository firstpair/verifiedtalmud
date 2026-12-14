import VerifiedTalmud.Catalog
/-! 61a:7–8. The Sifra, Rabbi Yehuda’s, includes the eleventh as a peace offering; the ninth is not sanctified. The flags mark animal tithe in the present time and the risk of a mishap (misuse of a sacred animal); with both one may not keep them. Rabbi Shimon “son of Rabbi Abba” is linked to rabbi-shimon-b-abba, Rabbi Yoḥanan’s student, whose aliases include this form. -/
namespace Talmud.EleventhAsPeaceOfferingAndTheMishap
open Catalog

def paragraph7 : List String := ["סתם", "סיפרא", "מני", "רבי", "יהודה", "וקתני", "מן", "הבקר", "לרבות", "אחד", "עשר", "לשלמים"]
def paragraph8 : List String := ["אלא", "תרגמה", "ר'", "שמעון", "ברבי", "אבא", "קמיה", "דר'", "יוחנן", "במעשר", "בזמן", "הזה", "עסקינן", "ומשום", "תקלה"]

def words : List String := paragraph7 ++ paragraph8
abbrev peaceOffering (counted : Nat) : Bool := counted == 11
abbrev mayKeep (tithesToday mishap : Bool) : Bool := !(tithesToday && mishap)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["מני", "רבי", "יהודה"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 14).take 4 = ["ר'", "שמעון", "ברבי", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["קמיה", "דר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 12 = ["סתם", "סיפרא", "מני", "רבי", "יהודה", "וקתני", "מן", "הבקר", "לרבות", "אחד", "עשר", "לשלמים"]) ∧
    (peaceOffering 11 = true ∧ peaceOffering 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["במעשר", "בזמן", "הזה", "עסקינן", "ומשום", "תקלה"]) ∧
    (mayKeep t m = false ↔ (t = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.EleventhAsPeaceOfferingAndTheMishap
