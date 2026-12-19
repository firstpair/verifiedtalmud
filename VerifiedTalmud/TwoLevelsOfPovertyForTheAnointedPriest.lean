import VerifiedTalmud.Catalog
/-! 9a:13–14. For Rabbi Shimon’s first list compare the ruler with the anointed priest. Testimony excludes the former, sanctuary impurity the latter. Take the court as exempt throughout. Rav Huna son of Rav Yehoshua assigns the blanket exemption to extreme poverty. Rabbi Shimon then agrees with Rabbi Akiva on the meal offering, leaving the two oath cases different at the less severe level. -/
namespace Talmud.TwoLevelsOfPovertyForTheAnointedPriest
open Catalog

def paragraph13 : List String := ["שמיעת", "הקול", "ובטוי", "שפתים", "וטומאת", "מקדש", "וקדשיו", "בית", "דין", "פטורין", "נשיא", "ומשיח", "חייבין", "אלא", "שאין", "הנשיא", "חייב", "בשמיעת", "הקול", "ולא", "משיח", "בטומאת", "מקדש", "וקדשיו", "כל", "שהוא", "בעולה", "ויורד", "נשיא", "כיוצא", "בו", "משיח", "ובית", "דין", "פטורין"]
def paragraph14 : List String := ["הא", "גופא", "קשיא", "אמרת", "שאין", "משיח", "חייב", "בטומאת", "מקדש", "וקדשיו", "בטומאת", "מקדש", "וקדשיו", "הוא", "דפטור", "אבל", "בשמיעת", "הקול", "ובטוי", "שפתים", "חייב", "אימא", "סיפא", "כל", "שהוא", "בעולה", "ויורד", "נשיא", "כיוצא", "בו", "משיח", "ובית", "דין", "פטורין", "קתני", "משיח", "ובית", "דין", "פטורין", "מה", "בית", "דין", "פטורין", "מכולהון", "אף", "משיח", "פטור", "מכולהון"]

def words : List String := paragraph13 ++ paragraph14
def context9ap12 : List String := ["גמ׳", "תניא", "ר\"ש", "היה", "נותן", "כלל", "כל", "שהיחיד", "באשם", "תלוי", "הנשיא", "כיוצא", "בו", "משיח", "וב\"ד", "פטורין", "וכל", "שהוא", "באשם", "ודאי", "נשיא", "ומשיח", "כיוצא", "בהן", "וב\"ד", "פטורין"]
def context9bp2 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "לא", "קשיא", "כאן", "בדלות", "כאן", "בדלי", "דלות", "ור\"ש", "סבר", "לה", "כר\"ע", "בחדא", "ופליג", "עליה", "בחדא", "סבר", "לה", "כר\"ע", "בדלי", "דלות", "דפטור", "ופליג", "עליה", "בדלות:"]
def context9bp1 : List String := ["קשיין", "אהדדי"]
inductive Offense where
  | testimony | utterance | temple
  deriving DecidableEq
def leader (c : Offense) := c != .testimony
def priest (extreme : Bool) (c : Offense) := !extreme && c != .temple
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context9ap12.drop 2).take 1 = ["ר\"ש"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context9bp2.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((context9bp2.drop 16).take 1 = ["כר\"ע"]) else
  false

theorem textualCase (c : Offense) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 6 = ["בית", "דין", "פטורין", "נשיא", "ומשיח", "חייבין"] ∧
     (words.drop 14).take 10 = ["שאין", "הנשיא", "חייב", "בשמיעת", "הקול", "ולא", "משיח", "בטומאת", "מקדש", "וקדשיו"] ∧
     (words.drop 31).take 4 = ["משיח", "ובית", "דין", "פטורין"]) ∧
    ((leader c = priest false c ↔ c = .utterance) ∧ (leader c = false ↔ c = .testimony)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Offense) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 50).take 6 = ["אבל", "בשמיעת", "הקול", "ובטוי", "שפתים", "חייב"] ∧
     (words.drop 74).take 9 = ["מה", "בית", "דין", "פטורין", "מכולהון", "אף", "משיח", "פטור", "מכולהון"]) ∧
    (((context9bp1.drop 0).take 2 = ["קשיין", "אהדדי"] ∧ (context9bp2.drop 8).take 5 = ["כאן", "בדלות", "כאן", "בדלי", "דלות"] ∧ (context9bp2.drop 24).take 6 = ["בדלי", "דלות", "דפטור", "ופליג", "עליה", "בדלות:"]) ∧ (priest true c = false ∧ (priest false c ≠ priest true c ↔ c ≠ .temple))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoLevelsOfPovertyForTheAnointedPriest
