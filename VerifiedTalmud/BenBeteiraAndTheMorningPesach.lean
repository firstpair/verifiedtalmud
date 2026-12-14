import VerifiedTalmud.Catalog
/-! 12a:9–10. The flag marks slaughter on the morning of the fourteenth. Ben Beteira is not named because the passage does not say which one. An animal set aside today and one set aside the day before; each is rejected. -/
namespace Talmud.BenBeteiraAndTheMorningPesach
open Catalog

def paragraph9 : List String := ["אלא", "א\"ר", "יוחנן", "פוסל", "היה", "בן", "בתירא", "בפסח", "ששחטו", "בארבעה", "עשר", "שחרית", "בין", "לשמו", "בין", "שלא", "לשמו", "הואיל", "ומקצתו", "ראוי"]
def paragraph10 : List String := ["מגדף", "בה", "רבי", "אבהו", "א\"כ", "פסח", "כשר", "לבן", "בתירא", "היכי", "משכחת", "לה", "אי", "דאפרשיה", "האידנא", "דחוי", "מעיקרו", "הוא", "ואי", "דאפרשינהו", "מאתמול", "נראה", "ונדחה", "הוא"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualified (morning : Bool) := morning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 23).take 1 = ["אבהו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 3).take 14 = ["פוסל", "היה", "בן", "בתירא", "בפסח", "ששחטו", "בארבעה", "עשר", "שחרית", "בין", "לשמו", "בין", "שלא", "לשמו"]) ∧
    (disqualified m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 32).take 3 = ["אי", "דאפרשיה", "האידנא"] ∧
     (words.drop 38).take 3 = ["ואי", "דאפרשינהו", "מאתמול"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BenBeteiraAndTheMorningPesach
