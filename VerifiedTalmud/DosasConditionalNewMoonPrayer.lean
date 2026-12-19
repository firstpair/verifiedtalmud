import VerifiedTalmud.Catalog
/-! 40a:9. Use the full wording of Rabbi Dosa ben Harkinas at 39a:11. Index the first day as one. Today or tomorrow and today or yesterday then describe the same pair of dates. Rabba recalls the question in Rav Huna’s school. Rejection of the full formulation can coexist with mentioning the New Moon if the condition alone is disputed. -/
namespace Talmud.DosasConditionalNewMoonPrayer
open Catalog

def words : List String := ["ר'", "דוסא", "אומר", "העובר", "לפני", "התיבה", "כו':"]

def context39ap11 : List String := ["ר'", "דוסא", "בן", "הרכינס", "אומר", "העובר", "לפני", "התיבה", "ביו\"ט", "של", "ר\"ה", "אומר", "החליצנו", "ה'", "אלהינו", "את", "יום", "ראש", "החדש", "הזה", "אם", "היום", "אם", "למחר", "ולמחר", "הוא", "אומר", "אם", "היום", "אם", "אמש", "ולא", "הודו", "לו", "חכמים:"]
def context40ap10 : List String := ["אמר", "רבה", "כי", "הוינן", "בי", "רב", "הונא", "איבעיא", "לן", "מהו", "להזכיר", "של", "ראש", "חדש", "בראש", "השנה", "כיון", "דחלוקין", "במוספין", "אמרינן", "או", "דילמא", "זכרון", "אחד", "עולה", "לכאן", "ולכאן"]
def context40ap11 : List String := ["אמר", "לן", "תניתוה", "רבי", "דוסא", "אומר", "העובר", "לפני", "התיבה", "כו'", "מאי", "לאו", "להזכיר"]
def context40ap12 : List String := ["לא", "להתנות"]
def first (d : Nat) := d = 1 ∨ d = 1 + 1
def nextDay (d : Nat) := d = 2 ∨ d + 1 = 2
def agrees (mention condition : Bool) := mention && condition
def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa-b-harkinas» then decide ((context39ap11.drop 0).take 4 = ["ר'", "דוסא", "בן", "הרכינס"]) else
  if p = «rav-huna» then decide ((context40ap10.drop 5).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-nachmani» then decide ((context40ap10.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     (words.drop 0).take 6 = ["ר'", "דוסא", "אומר", "העובר", "לפני", "התיבה"]) ∧
    (((context39ap11.drop 16).take 8 = ["יום", "ראש", "החדש", "הזה", "אם", "היום", "אם", "למחר"] ∧ (context39ap11.drop 27).take 4 = ["אם", "היום", "אם", "אמש"]) ∧ ((first d ↔ nextDay d) ∧ (first d ↔ 1 ≤ d ∧ d ≤ 2))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold first nextDay
  omega

theorem consequence (mention condition : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 4 = ["העובר", "לפני", "התיבה", "כו':"]) ∧
    (((context40ap11.drop 10).take 3 = ["מאי", "לאו", "להזכיר"] ∧ (context40ap12.drop 0).take 2 = ["לא", "להתנות"]) ∧ ((agrees mention condition = false ∧ mention = true) ↔ mention = true ∧ condition = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mention <;> cases condition <;> decide

end Talmud.DosasConditionalNewMoonPrayer
