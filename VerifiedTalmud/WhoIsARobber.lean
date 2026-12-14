import VerifiedTalmud.Catalog
/-! 79b:4–7. The flags mark hiding, hiding only so that victims will not flee, and the view of Rabbi Yoḥanan. Rabbi Abahu’s robber acts openly, like Benaiah son of Jehoiada; Rabbi Yoḥanan counts the ambushers of Shechem too. Rabban Yoḥanan ben Zakkai: the robber treats servant and master alike, the thief fears people and not God. The first flag marks respect for people’s eyes and the second respect for God’s. -/
namespace Talmud.WhoIsARobber
open Catalog

def paragraph4 : List String := ["ואלא", "גזלן", "היכי", "דמי", "אמר", "ר'", "אבהו", "כגון", "בניהו", "בן", "יהוידע", "שנאמר", "(שמואל", "ב", "כג,", "כא)", "ויגזל", "את", "החנית", "מיד", "המצרי", "ויהרגהו", "בחניתו"]
def paragraph5 : List String := ["ר'", "יוחנן", "אמר", "כגון", "בעלי", "שכם", "שנאמר", "(שופטים", "ט,", "כה)", "וישימו", "לו", "בעלי", "שכם", "מארבים", "על", "ראשי", "ההרים", "ויגזלו", "[את]", "כל", "אשר", "יעבר", "עליהם", "בדרך"]
def paragraph6 : List String := ["ור'", "אבהו", "מאי", "טעמא", "לא", "אמר", "מהאי", "אמר", "לך", "כיון", "דמטמרי", "איטמורי", "לא", "גזלני", "נינהו", "ור'", "יוחנן", "הא", "דקא", "מטמרי", "דלא", "ניחזינהו", "אינשי", "וניערקו", "מנייהו"]
def paragraph7 : List String := ["שאלו", "תלמידיו", "את", "רבן", "יוחנן", "בן", "זכאי", "מפני", "מה", "החמירה", "תורה", "בגנב", "יותר", "מגזלן", "אמר", "להן", "זה", "השוה", "כבוד", "עבד", "לכבוד", "קונו", "וזה", "לא", "השוה", "כבוד", "עבד", "לכבוד", "קונו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev isRobber (hides hidesToAmbush yochananView : Bool) := !hides || (yochananView && hidesToAmbush)
abbrev treatedMoreSeverely (honoursServant honoursMaster : Bool) := honoursServant && !honoursMaster

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 6).take 2 = ["אבהו", "כגון"]) else
  if p = «beniyahu» then decide ((words.drop 8).take 3 = ["בניהו", "בן", "יהוידע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 3 = ["יוחנן", "אמר", "כגון"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 76).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (a y : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «beniyahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 41).take 7 = ["ויגזלו", "[את]", "כל", "אשר", "יעבר", "עליהם", "בדרך"]) ∧
    (isRobber false a y = true ∧ isRobber true true true = true ∧ isRobber true a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «beniyahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 89).take 6 = ["זה", "השוה", "כבוד", "עבד", "לכבוד", "קונו"]) ∧
    (treatedMoreSeverely true false = true ∧ treatedMoreSeverely s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhoIsARobber
