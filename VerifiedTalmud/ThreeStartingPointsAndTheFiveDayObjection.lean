import VerifiedTalmud.Catalog
/-! 13a:10–13. Use twelfths of maturity. Joshua supplies the chronology. Zero, a sixth and a quarter correspond to zero, two and three units. Use total possible growth over five days as a parameter. Daniel supplies the image of rapid growth, without specifying a rate. -/
namespace Talmud.ThreeStartingPointsAndTheFiveDayObjection
open Catalog

def paragraph10 : List String := ["ודלמא", "עייל", "ולא", "קים", "להו", "אלא", "קים", "להו", "הכא", "נמי", "קים", "להו"]
def paragraph11 : List String := ["ודלמא", "לא", "עייל", "כלל", "אבל", "היכא", "דעייל", "ריבעא", "בין", "שליש", "לפחות", "משליש", "לא", "קים", "להו"]
def paragraph12 : List String := ["לא", "סלקא", "דעתך", "דכתיב", "(יהושע", "ד,", "יט)", "והעם", "עלו", "מן", "הירדן", "בעשור", "לחדש", "ואי", "ס\"ד", "דלא", "עייל", "כלל", "בחמשה", "יומי", "מי", "קא", "מליא"]
def paragraph13 : List String := ["אלא", "מאי", "דעייל", "רבעא", "או", "דנקא", "אכתי", "בחמשה", "יומי", "מי", "קא", "מליא", "אלא", "מאי", "אית", "לך", "למימר", "(דניאל", "יא,", "מא)", "ארץ", "צבי", "כתיב", "בה", "ה\"נ", "ארץ", "צבי", "כתיב", "בה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev sources := («joshua»,«daniel»)
abbrev ripe (start growth : Nat) := 12 ≤ start + growth

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 31).take 1 = ["(יהושע"]) else
  if p = «daniel» then decide ((words.drop 67).take 1 = ["(דניאל"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 20).take 4 = ["בין", "שליש", "לפחות", "משליש"] ∧
     (words.drop 31).take 3 = ["(יהושע", "ד,", "יט)"] ∧
     (words.drop 45).take 5 = ["בחמשה", "יומי", "מי", "קא", "מליא"] ∧
     (words.drop 52).take 4 = ["דעייל", "רבעא", "או", "דנקא"]) ∧
    (sources.1 = «joshua» ∧ ([0,2,3] : List Nat).all (· < 4) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Nat) :
    (inPassage «joshua» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 56).take 6 = ["אכתי", "בחמשה", "יומי", "מי", "קא", "מליא"] ∧
     (words.drop 67).take 7 = ["(דניאל", "יא,", "מא)", "ארץ", "צבי", "כתיב", "בה"]) ∧
    (sources.2 = «daniel» ∧ (ripe 0 g → ripe 2 g ∧ ripe 3 g)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · unfold ripe; omega

end Talmud.ThreeStartingPointsAndTheFiveDayObjection
