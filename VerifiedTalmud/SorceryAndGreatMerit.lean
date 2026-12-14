import VerifiedTalmud.Catalog
/-! 67b:9–10. Rabbi Yoḥanan’s saying shows sorcery is to be feared; the answer exempts one of great merit. Rabbi Ḥanina is taken as bar Ḥama. Word 1 is belateihem and word 2 belahateihem; art 1 is the work of demons and art 2 sorcery. -/
namespace Talmud.SorceryAndGreatMerit
open Catalog

def paragraph9 : List String := ["איני", "והאמר", "רבי", "יוחנן", "למה", "נקרא", "שמן", "מכשפים", "שמכחישין", "פמליא", "של", "מעלה", "שאני", "רבי", "חנינא", "דנפיש", "זכותיה"]
def paragraph10 : List String := ["אמר", "רבי", "אייבו", "בר", "נגרי", "אמר", "רבי", "חייא", "בר", "אבא", "בלטיהם", "אלו", "מעשה", "שדים", "בלהטיהם", "אלו", "מעשה", "כשפים", "וכן", "הוא", "אומר", "(בראשית", "ג,", "כד)", "ואת", "להט", "החרב", "המתהפכת"]

def words : List String := paragraph9 ++ paragraph10
abbrev harmed (greatMerit sorcery : Bool) := sorcery && !greatMerit
abbrev art (word : Nat) : Nat := if word = 1 then 1 else if word = 2 then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 12).take 3 = ["שאני", "רבי", "חנינא"]) else
  if p = «rebbi-ayvu-b-naggari» then decide ((words.drop 19).take 3 = ["אייבו", "בר", "נגרי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 24).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rebbi-ayvu-b-naggari» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 12).take 5 = ["שאני", "רבי", "חנינא", "דנפיש", "זכותיה"]) ∧
    (harmed m s = true ↔ (m = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rebbi-ayvu-b-naggari» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 27).take 8 = ["בלטיהם", "אלו", "מעשה", "שדים", "בלהטיהם", "אלו", "מעשה", "כשפים"]) ∧
    (art 1 = 1 ∧ art 2 = 2 ∧ art 1 ≠ art 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SorceryAndGreatMerit
