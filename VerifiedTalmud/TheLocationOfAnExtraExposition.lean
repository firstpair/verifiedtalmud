import VerifiedTalmud.Catalog
/-! 54b:11–12. In the question from Ravina to Rava an inference attributed to Rabbi Yona frees an expression for another case. Under preference for equal penalties alone a free expression in a different class is still insufficient. The answer permits another exposition in a verse devoted to them. This supplies a reason for a different location only when the expression is free. -/
namespace Talmud.TheLocationOfAnExtraExposition
open Catalog

def paragraph11 : List String := ["מכדי", "בהמה", "חייבי", "מיתות", "בית", "דין", "היא", "מאי", "טעמא", "כתיב", "להעראה", "דידה", "גבי", "חייבי", "כריתות", "לכתוב", "גבי", "מיתת", "בית", "דין", "ונילף", "מיתת", "ב\"ד", "ממיתת", "ב\"ד"]
def paragraph12 : List String := ["איידי", "דכוליה", "קרא", "לדרשא", "אתי", "כתיב", "ביה", "נמי", "הא", "מילתא", "לדרשא"]

def words : List String := paragraph11 ++ paragraph12
def context54bp9 : List String := ["לכדבעא", "מיניה", "רבינא", "מרבא", "המערה", "בזכור", "מהו", "בזכור", "משכבי", "אשה", "כתיבא"]
def context54bp10 : List String := ["אלא", "המערה", "בבהמה", "מהו", "אמר", "ליה", "אם", "אינו", "ענין", "להעראה", "דכתיבא", "גבי", "אחות", "אב", "ואחות", "אם", "דאתיא", "בהקישא", "מדרבי", "יונה", "תנהו", "ענין", "להעראה", "דבהמה"]
def preferred (samePenalty exegetical : Bool) := samePenalty || exegetical
def available (neededHere samePenalty exegetical : Bool) := !neededHere && preferred samePenalty exegetical
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context54bp9.drop 2).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((context54bp9.drop 3).take 1 = ["מרבא"]) else
  if p = «rabbi-yonah» then decide ((context54bp10.drop 18).take 2 = ["מדרבי", "יונה"]) else
  false

theorem textualCase (needed : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 1).take 6 = ["בהמה", "חייבי", "מיתות", "בית", "דין", "היא"] ∧
     (words.drop 12).take 3 = ["גבי", "חייבי", "כריתות"] ∧
     (words.drop 20).take 5 = ["ונילף", "מיתת", "ב\"ד", "ממיתת", "ב\"ד"]) ∧
    (((context54bp10.drop 6).take 10 = ["אם", "אינו", "ענין", "להעראה", "דכתיבא", "גבי", "אחות", "אב", "ואחות", "אם"]) ∧ (available needed true false ≠ available needed false false ↔ needed = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases needed <;> decide

theorem consequence (needed same : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 25).take 5 = ["איידי", "דכוליה", "קרא", "לדרשא", "אתי"] ∧
     (words.drop 30).take 6 = ["כתיב", "ביה", "נמי", "הא", "מילתא", "לדרשא"]) ∧
    (((context54bp10.drop 6).take 10 = ["אם", "אינו", "ענין", "להעראה", "דכתיבא", "גבי", "אחות", "אב", "ואחות", "אם"]) ∧ (available needed same true ≠ available needed same false ↔ needed = false ∧ same = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases needed <;> cases same <;> decide

end Talmud.TheLocationOfAnExtraExposition
