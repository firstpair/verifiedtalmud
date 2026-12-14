import VerifiedTalmud.Catalog
/-! 68b:14. Index days from a common origin. Assume the encounter precedes the death and the report at Shavuot is accurate. Allow the death and report on the same day. Under these bounds the full elapsed interval is attained only by a death on the inquiry day. No causal connection to the exchange is assumed. -/
namespace Talmud.TarfonFestivalInterval
open Catalog

def words : List String := ["שתק", "רבי", "טרפון", "צהבו", "פניו", "של", "רבי", "יהודה", "בן", "נחמיה", "אמר", "לו", "רבי", "עקיבא", "יהודה", "צהבו", "פניך", "שהשבת", "את", "זקן", "תמהני", "אם", "תאריך", "ימים", "אמר", "רבי", "יהודה", "ברבי", "אלעאי", "אותו", "הפרק", "פרס", "הפסח", "היה", "כשעליתי", "לעצרת", "שאלתי", "אחריו", "יהודה", "בן", "נחמיה", "היכן", "הוא", "ואמרו", "לי", "נפטר", "והלך", "לו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 2).take 1 = ["טרפון"]) else
  if p = «rabbi-yehudah-b-nechemiah» then decide ((words.drop 9).take 1 = ["נחמיה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["עקיבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 1 = ["אלעאי"]) else
  false

theorem textualCase (encounter death inquiry : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yehudah-b-nechemiah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 5 = ["אותו", "הפרק", "פרס", "הפסח", "היה"] ∧
     (words.drop 34).take 4 = ["כשעליתי", "לעצרת", "שאלתי", "אחריו"]) ∧
    (encounter < death → death ≤ inquiry → 0 < death - encounter ∧ death - encounter ≤ inquiry - encounter) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a d b : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yehudah-b-nechemiah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 5 = ["ואמרו", "לי", "נפטר", "והלך", "לו"]) ∧
    (a < d → d ≤ b → (d - a = b - a ↔ d = b)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TarfonFestivalInterval
