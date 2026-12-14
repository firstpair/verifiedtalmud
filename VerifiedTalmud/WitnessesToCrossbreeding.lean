import VerifiedTalmud.Catalog
/-! 91a:10–11. For adulterers it is enough that they are seen acting as adulterers do. For crossbreeding animals the act itself must be seen. Without the word for diverse kinds one would forbid it always. With that word the ban applies only to different species. -/
namespace Talmud.WitnessesToCrossbreeding
open Catalog

def paragraph10 : List String := ["דאמר", "שמואל", "ובמנאפים", "עד", "שיראו", "כדרך", "המנאפים", "ובכלאים", "עד", "שיכניס", "כמכחול", "בשפופרת"]
def paragraph11 : List String := ["מתיב", "רב", "אחדבוי", "בר", "אמי", "אילו", "נאמר", "(ויקרא", "יט,", "יט)", "בהמתך", "לא", "תרביע", "הייתי", "אומר", "לא", "יאחוז", "אדם", "הבהמה", "בשעה", "שעולה", "עליה", "זכר", "ת\"ל", "כלאים"]

def words : List String := paragraph10 ++ paragraph11
abbrev liable (crossbreeding mannerSeen insertionSeen : Bool) : Bool := if crossbreeding then insertionSeen else mannerSeen
abbrev mayNotHold (verseSaysKilayim differentSpecies : Bool) := !verseSaysKilayim || differentSpecies

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["דאמר", "שמואל"]) else
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 14).take 3 = ["אחדבוי", "בר", "אמי"]) else
  false

theorem textualCase (m i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 7).take 5 = ["ובכלאים", "עד", "שיכניס", "כמכחול", "בשפופרת"]) ∧
    (liable false m i = m ∧ liable true m i = i) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 27).take 8 = ["לא", "יאחוז", "אדם", "הבהמה", "בשעה", "שעולה", "עליה", "זכר"]) ∧
    (mayNotHold true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WitnessesToCrossbreeding
