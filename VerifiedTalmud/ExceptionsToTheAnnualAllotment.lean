import VerifiedTalmud.Catalog
/-! 16a:1–3. Study denotes the expense of teaching one’s children Torah. Classify exceptions without assigning a monetary amount. Separate Rabbi Abbahu’s calendar identification from two alternative lexical supports for reading ḥok as an allowance. -/
namespace Talmud.ExceptionsToTheAnnualAllotment
open Catalog

def paragraph1 : List String := ["כל", "מזונותיו", "של", "אדם", "קצובים", "לו", "מראש", "השנה", "ועד", "יום", "הכפורים", "חוץ", "מהוצאת", "שבתות", "והוצאת", "י\"ט", "והוצאת", "בניו", "לתלמוד", "תורה", "שאם", "פחת", "פוחתין", "לו", "ואם", "הוסיף", "מוסיפין", "לו"]
def paragraph2 : List String := ["א\"ר", "אבהו", "מאי", "קראה", "(תהלים", "פא,", "ד)", "תקעו", "בחדש", "שופר", "(בכסא)", "ליום", "חגנו", "איזהו", "חג", "שהחדש", "מתכסה", "בו", "הוי", "אומר", "זה", "ראש", "השנה", "וכתיב", "(תהלים", "פא,", "ה)", "כי", "חק", "לישראל", "הוא", "משפט", "לאלהי", "יעקב"]
def paragraph3 : List String := ["מאי", "משמע", "דהאי", "חק", "לישנא", "דמזוני", "הוא", "דכתיב", "(בראשית", "מז,", "כב)", "ואכלו", "את", "חקם", "אשר", "נתן", "להם", "פרעה", "מר", "זוטרא", "אמר", "מהכא", "(משלי", "ל,", "ח)", "הטריפני", "לחם", "חקי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev adjusts (sabbath festival study : Bool) := sabbath || festival || study
abbrev support (festivalDate ration bread : Bool) := festivalDate && (ration || bread)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 29).take 1 = ["אבהו"]) else
  if p = «jacob» then decide ((words.drop 61).take 1 = ["יעקב"]) else
  if p = «pharaoh» then decide ((words.drop 79).take 1 = ["פרעה"]) else
  if p = «mar-zutra» then decide ((words.drop 81).take 1 = ["זוטרא"]) else
  false

theorem textualCase (s f t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «jacob» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 11).take 9 = ["חוץ", "מהוצאת", "שבתות", "והוצאת", "י\"ט", "והוצאת", "בניו", "לתלמוד", "תורה"]) ∧
    (adjusts s f t = false ↔ s = false ∧ f = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases t <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «jacob» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 46).take 5 = ["הוי", "אומר", "זה", "ראש", "השנה"] ∧
     (words.drop 73).take 7 = ["ואכלו", "את", "חקם", "אשר", "נתן", "להם", "פרעה"] ∧
     (words.drop 87).take 3 = ["הטריפני", "לחם", "חקי"]) ∧
    (support d r true ≠ support d r false ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.ExceptionsToTheAnnualAllotment
