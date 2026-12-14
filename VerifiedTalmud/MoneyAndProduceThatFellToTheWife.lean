import VerifiedTalmud.Catalog
/-! 79a:9–10. The first flag says Rabbi Meir’s view is followed, the second that the produce was still attached to the ground. Money or detached produce buys land whose fruits the husband eats, on both views. Rabbi Meir assesses the land with and without the produce and buys land with the surplus; the Sages give attached produce to the husband, so no land is bought. -/
namespace Talmud.MoneyAndProduceThatFellToTheWife
open Catalog

def paragraph9 : List String := ["מתני׳", "נפלו", "לה", "כספים", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "פירות", "התלושין", "מן", "הקרקע", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]
def paragraph10 : List String := ["[פירות]", "המחוברים", "בקרקע", "א\"ר", "מאיר", "שמין", "אותה", "כמה", "היא", "יפה", "בפירות", "וכמה", "היא", "יפה", "בלא", "פירות", "ומותר", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "וחכ\"א", "המחוברים", "לקרקע", "שלו", "והתלושין", "מן", "הקרקע", "שלה", "וילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]

def words : List String := paragraph9 ++ paragraph10
abbrev landBought (meirView attached : Bool) : Bool := meirView || !attached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 24).take 2 = ["מאיר", "שמין"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 7 = ["פירות", "התלושין", "מן", "הקרקע", "ילקח", "בהן", "קרקע"]) ∧
    (landBought m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 6 = ["שמין", "אותה", "כמה", "היא", "יפה", "בפירות"]) ∧
    (landBought true a = true ∧ landBought false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MoneyAndProduceThatFellToTheWife
