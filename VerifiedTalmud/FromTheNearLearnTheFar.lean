import VerifiedTalmud.Catalog
/-! 61b:11–13. The first flag says the enticer described the gods of the near peoples, the second that the listener infers from them the far ones; Rava reads the verse so. The flag says the idolater is an apostate Jew; Rav Ashi sets the latter clause there. Ravina’s answer that follows is outside this span. -/
namespace Talmud.FromTheNearLearnTheFar
open Catalog

def paragraph11 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דכתיב", "(דברים", "יג,", "ח)", "מאלהי", "העמים", "אשר", "סביבותיכם", "הקרובים", "אליך", "וגו'", "מה", "לי", "קרובים", "ומה", "לי", "רחוקים", "הכי", "קא\"ל", "מטיבותן", "של", "קרובים", "אתה", "למד", "מה", "טיבותן", "של", "רחוקים"]
def paragraph12 : List String := ["מאי", "לאו", "דאמר", "ליה", "כך", "אוכלת", "כך", "שותה", "כך", "מטיבה", "כך", "מריעה", "ש\"מ"]
def paragraph13 : List String := ["רב", "אשי", "אמר", "סיפא", "בישראל", "מומר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev knowsFar (heardNear inferred : Bool) : Bool := heardNear && inferred
abbrev latterClause (p : Person) (apostateJew : Bool) : Bool := decide (p = «rav-ashi») && apostateJew

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 9 = ["מטיבותן", "של", "קרובים", "אתה", "למד", "מה", "טיבותן", "של", "רחוקים"]) ∧
    (knowsFar a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 46).take 6 = ["רב", "אשי", "אמר", "סיפא", "בישראל", "מומר"]) ∧
    (latterClause «rav-ashi» b = b ∧ latterClause «rava» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FromTheNearLearnTheFar
