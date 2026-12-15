import VerifiedTalmud.Catalog
/-! 64a:1–2. The flags mark that we follow Rabbi Eliezer and that the vow concerns a matter between him and his parents. Rabbi Eliezer permits it; the Rabbis forbid it in general. The flags are as before. In a matter between him and his parents the Rabbis agree that one opens with their honor. Rabbi Tzadok, who argues for the Rabbis, is left unnamed because the catalog cannot yet tell its two Rabbi Tzadoks apart; Rabbi Eliezer is ben Hyrcanus. -/
namespace Talmud.OpeningAVowWithParentsHonor
open Catalog

def paragraph1 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "פותחין", "לאדם", "בכבוד", "אביו", "ואמו", "וחכמים", "אוסרין"]
def paragraph2 : List String := ["אמר", "רבי", "צדוק", "עד", "שפותחין", "לו", "בכבוד", "אביו", "ואמו", "יפתחו", "לו", "בכבוד", "המקום", "אם", "כן", "אין", "נדרים", "מודים", "חכמים", "לר'", "אליעזר", "בדבר", "שבינו", "לבין", "אביו", "ואמו", "שפותחין", "לו", "בכבוד", "אביו", "ואמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayOpenWithParents (eliezerView matterWithParents : Bool) : Bool := eliezerView || matterWithParents

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 7 = ["פותחין", "לאדם", "בכבוד", "אביו", "ואמו", "וחכמים", "אוסרין"]) ∧
    (mayOpenWithParents e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 9 = ["מודים", "חכמים", "לר'", "אליעזר", "בדבר", "שבינו", "לבין", "אביו", "ואמו"]) ∧
    (mayOpenWithParents e true = true ∧ (mayOpenWithParents e m = false ↔ e = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

end Talmud.OpeningAVowWithParentsHonor
