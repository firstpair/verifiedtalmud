import VerifiedTalmud.Catalog
/-! 55a:4–5. Number the six selections in the order of this baraita. Skip the Sabbath slot for ordinary songs. The schedule grounds the objection to Rabbi Aha bar Hanina at 55a:7. The sixth song is Yimotu. With only six slots and one reserved for Sabbath, precisely the first five songs still fit. -/
namespace Talmud.SixSongsWithOneSabbath
open Catalog

def paragraph4 : List String := ["ועוד", "תניא", "בחולו", "של", "מועד", "בראשון", "מה", "היו", "אומרים", "(תהלים", "כט,", "א)", "הבו", "לה'", "בני", "אלים", "בשני", "מה", "היו", "אומרים", "(תהלים", "נ,", "טז)", "ולרשע", "אמר", "אלהים", "בשלישי", "מה", "היו", "אומרים", "(תהלים", "צד,", "טז)", "מי", "יקום", "לי", "עם", "מרעים"]
def paragraph5 : List String := ["ברביעי", "מה", "היו", "אומרים", "(תהלים", "צד,", "ח)", "בינו", "בוערים", "בעם", "בחמישי", "מה", "היו", "אומרים", "(תהלים", "פא,", "ז)", "הסירותי", "מסבל", "שכמו", "בששי", "מה", "היו", "אומרים", "(תהלים", "פב,", "ה)", "ימוטו", "כל", "מוסדי", "ארץ", "ואם", "חל", "שבת", "באחד", "מהם", "ימוטו", "ידחה"]

def words : List String := paragraph4 ++ paragraph5
def context55ap7 : List String := ["תיובתא", "דר'", "אחא", "בר", "חנינא", "תיובתא", "והא", "ר'", "אחא", "בר", "חנינא", "קרא", "ומתניתא", "קאמר"]
abbrev slot2025 (song sabbath : Nat) := if song < sabbath then song else song + 1
def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((context55ap7.drop 1).take 4 = ["דר'", "אחא", "בר", "חנינא"]) else
  false

theorem textualCase (i j s : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 5).take 4 = ["בראשון", "מה", "היו", "אומרים"] ∧
     (words.drop 26).take 4 = ["בשלישי", "מה", "היו", "אומרים"] ∧
     (words.drop 38).take 4 = ["ברביעי", "מה", "היו", "אומרים"]) ∧
    (i < j → slot2025 i s < slot2025 j s) := by
  refine ⟨by decide, ?_⟩
  unfold slot2025
  split <;> split <;> omega

theorem consequence (s i : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 58).take 4 = ["בששי", "מה", "היו", "אומרים"] ∧
     (words.drop 69).take 7 = ["ואם", "חל", "שבת", "באחד", "מהם", "ימוטו", "ידחה"]) ∧
    (1 ≤ s → s ≤ 6 → 1 ≤ i → i ≤ 6 → (slot2025 i s ≤ 6 ↔ i < 6)) := by
  refine ⟨by decide, ?_⟩
  unfold slot2025
  split <;> omega

end Talmud.SixSongsWithOneSabbath
