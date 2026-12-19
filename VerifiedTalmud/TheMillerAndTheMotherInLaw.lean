import VerifiedTalmud.Catalog
/-! 61b:7–10. Use Rabbi Yirmeya’s distinction between susceptible and unprepared produce. The first coordinate covers identity for tithe and seventh-year status, the second protection from acquisition of impurity. Rabbi Yehuda gives a special motive in the mother-in-law case. Count tithing before delivery and a second check on return if substitution is suspected. Susceptibility alone cannot require the second tithe. -/
namespace Talmud.TheMillerAndTheMotherInLaw
open Catalog

def paragraph7 : List String := ["ורמינהו", "המוליך", "חטין", "לטוחן", "כותי", "או", "לטוחן", "ע\"ה", "הרי", "אלו", "בחזקתן", "למעשר", "ולשביעית", "אבל", "לא", "לטומאה"]
def paragraph8 : List String := ["האי", "מאי", "רומיא", "לאו", "אוקימנא", "בפירות", "שלא", "הוכשרו"]
def paragraph9 : List String := ["ודקארי", "לה", "מאי", "קארי", "לה", "משום", "דקא", "בעי", "למירמי", "אחריתי", "עלה", "הרי", "אלו", "בחזקתן", "למעשר", "ולשביעית", "ולחלופי", "לא", "חיישינן"]
def paragraph10 : List String := ["ורמינהו", "הנותן", "לחמותו", "מעשר", "את", "שהוא", "נותן", "לה", "ואת", "שהוא", "נוטל", "הימנה", "מפני", "שחשודה", "מחלפת", "המתקלקל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context61bp6 : List String := ["אלא", "א\"ר", "ירמיה", "לא", "קשיא", "כאן", "בפירות", "שהוכשרו", "כאן", "בפירות", "שלא", "הוכשרו"]
def context61bp11 : List String := ["התם", "כדקתני", "טעמא", "אמר", "רבי", "יהודה", "רוצה", "היא", "בתקנת", "בתה", "ובושה", "מחתנה"]
def assured (sensitive suspectSwap : Bool) := (!suspectSwap, !sensitive)
def tithes (substitution : Bool) : Nat := if substitution then 2 else 1
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context61bp6.drop 1).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context61bp11.drop 4).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (sensitive : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 1).take 7 = ["המוליך", "חטין", "לטוחן", "כותי", "או", "לטוחן", "ע\"ה"] ∧
     (words.drop 10).take 6 = ["בחזקתן", "למעשר", "ולשביעית", "אבל", "לא", "לטומאה"] ∧
     (words.drop 19).take 5 = ["לאו", "אוקימנא", "בפירות", "שלא", "הוכשרו"]) ∧
    (((context61bp6.drop 5).take 7 = ["כאן", "בפירות", "שהוכשרו", "כאן", "בפירות", "שלא", "הוכשרו"]) ∧ ((assured sensitive false).1 = true ∧ ((assured sensitive false).2 = true ↔ sensitive = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sensitive <;> decide

theorem consequence (sensitive swap : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 3 = ["ולחלופי", "לא", "חיישינן"] ∧
     (words.drop 44).take 15 = ["הנותן", "לחמותו", "מעשר", "את", "שהוא", "נותן", "לה", "ואת", "שהוא", "נוטל", "הימנה", "מפני", "שחשודה", "מחלפת", "המתקלקל"]) ∧
    (((context61bp11.drop 6).take 6 = ["רוצה", "היא", "בתקנת", "בתה", "ובושה", "מחתנה"]) ∧ ((tithes swap = 2 ↔ (assured sensitive swap).1 = false) ∧ (assured sensitive swap).2 = (assured sensitive false).2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sensitive <;> cases swap <;> decide

end Talmud.TheMillerAndTheMotherInLaw
