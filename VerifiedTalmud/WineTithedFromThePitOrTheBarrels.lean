import VerifiedTalmud.Catalog
/-! 92b:9–10. The flags mark that we follow Rabbi Akiva and that the waste has been drained from the barrels. The first view makes it subject once it descends into the pit and its waste floats; Rabbi Akiva waits until it is drained in the barrels. Rabbi Hoshaya of the school is Rabbi Oshaya. The flags mark that in that place the man who plugs the barrel is the one who drains it, and that the laborers therefore assumed they were hired for both tasks. Then the hiring looks like a mistaken transaction. -/
namespace Talmud.WineTithedFromThePitOrTheBarrels
open Catalog

def paragraph9 : List String := ["והשתא", "דתני", "רב", "זביד", "בדבי", "ר'", "הושעיא", "יין", "משירד", "לבור", "ויקפה", "ור'", "עקיבא", "אומר", "משישלה", "בחביות", "אפי'", "תימא", "שלא", "נתפתחו", "חביותיו", "לבור", "דאמרו", "ליה", "לא", "הוה", "ידעינן", "דמשלי"]
def paragraph10 : List String := ["ונימא", "להו", "איבעי", "לכו", "אסוקי", "אדעתייכו", "דלמא", "משלי", "באתרא", "דההוא", "דשריק", "ההוא", "משלי"]

def words : List String := paragraph9 ++ paragraph10
abbrev wineTithable (akivaView drained : Bool) : Bool := !akivaView || drained
abbrev laborersExcused (sameMan assumedBoth : Bool) : Bool := sameMan && assumedBoth

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["רב", "זביד"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 5).take 2 = ["ר'", "הושעיא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 11).take 2 = ["ור'", "עקיבא"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 3 = ["משירד", "לבור", "ויקפה"]) ∧
    (wineTithable a d = false ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 5 = ["באתרא", "דההוא", "דשריק", "ההוא", "משלי"]) ∧
    (laborersExcused s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.WineTithedFromThePitOrTheBarrels
