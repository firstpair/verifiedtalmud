import VerifiedTalmud.Catalog
/-! 23b:9–10. First flag: an impure person touched part of the ashes; second: the parts count as joined. Then all the ashes are impure. Rabbi Shimon ben Beteira has no catalog entry and is left unnamed. First flag: the rule is an addition reported in the mishna; second: a verse states it. Rabbi Akiva added to the testimony, which marks the joining as a rabbinic rule. Reish Lakish then answers in the name of Bar Kappara. -/
namespace Talmud.AshesTouchedInPartAndBarKappara
open Catalog

def paragraph9 : List String := ["והא", "דרבנן", "היא", "ממאי", "מדקתני", "רישא", "העיד", "רבי", "שמעון", "בן", "בתירא", "על", "אפר", "חטאת", "שנגע", "הטמא", "במקצתו", "שטימא", "את", "כולו", "וקתני", "הוסיף", "ר\"ע"]
def paragraph10 : List String := ["אמר", "ר\"ל", "משום", "בר", "קפרא"]

def words : List String := paragraph9 ++ paragraph10
abbrev impureAll (touchedPart combinedByRabbis : Bool) : Bool := touchedPart && combinedByRabbis
abbrev rabbinic (addedInMishna torahVerse : Bool) : Bool := addedInMishna && !torahVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 22).take 1 = ["ר\"ע"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 24).take 1 = ["ר\"ל"]) else
  if p = «bar-kappara» then decide ((words.drop 26).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 14).take 6 = ["שנגע", "הטמא", "במקצתו", "שטימא", "את", "כולו"]) ∧
    (impureAll true true = true ∧ impureAll false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 20).take 3 = ["וקתני", "הוסיף", "ר\"ע"]) ∧
    (rabbinic true false = true ∧ rabbinic a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AshesTouchedInPartAndBarKappara
