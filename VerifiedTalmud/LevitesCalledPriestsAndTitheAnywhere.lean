import VerifiedTalmud.Catalog
/-! 86b:1–2. The flags mark a Levite and a priest whom Scripture calls a Levite. Rabbi Yehoshua ben Levi says that in twenty-four places priests are called Levites, so a priest may receive it too. “You may eat it in every place” gives the tithe to one who can eat it anywhere, which excludes a priest, who may not eat it in a cemetery. -/
namespace Talmud.LevitesCalledPriestsAndTitheAnywhere
open Catalog

def paragraph1 : List String := ["לכהן", "לכהן", "ולא", "ללוי", "אימא", "אף", "לכהן", "מאי", "טעמא", "דר'", "עקיבא", "דכתיב", "(במדבר", "יח,", "כו)", "ואל", "הלוים", "תדבר", "ואמרת", "אליהם", "בלוים", "קא", "משתעי", "קרא", "ואידך", "כדר'", "יהושע", "ב\"ל", "דאמר", "ר'", "יהושע", "ב\"ל", "בעשרים", "וארבעה", "מקומות", "נקראו", "כהנים", "לוים", "וזה", "אחד", "מהם", "(יחזקאל", "מד,", "טו)", "והכהנים", "הלוים", "בני", "צדוק"]
def paragraph2 : List String := ["ור\"ע", "הכא", "לא", "מצית", "אמרת", "דכתיב", "(במדבר", "יח,", "לא)", "ואכלתם", "אותו", "בכל", "מקום", "מי", "שיכול", "לאוכלו", "בכל", "מקום", "יצא", "כהן", "שאין", "יכול", "לאוכלו", "בבית", "הקברות", "ואידך", "כל", "היכא", "דבעי", "דלא", "בעי", "חומה", "ואי", "אכיל", "ליה", "בטומאת", "הגוף", "לא", "לקי"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayReceive (levite calledLevite : Bool) : Bool := levite || calledLevite
abbrev akivaGives (eatsAnywhere priest : Bool) : Bool := eatsAnywhere && !priest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["עקיבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 26).take 2 = ["יהושע", "ב\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 32).take 6 = ["בעשרים", "וארבעה", "מקומות", "נקראו", "כהנים", "לוים"]) ∧
    (mayReceive false true = true ∧ mayReceive true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 61).take 5 = ["מי", "שיכול", "לאוכלו", "בכל", "מקום"]) ∧
    (akivaGives e true = false ∧ akivaGives true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LevitesCalledPriestsAndTitheAnywhere
