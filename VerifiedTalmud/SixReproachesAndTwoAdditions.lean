import VerifiedTalmud.Catalog
/-! 43b:12. Compare the word positions of each admonition with the marker introducing the second report. The combined sequence is strictly ordered. Compare the three occurrences of the going-out formula with the first six and then with the expanded list. Its share falls from one half to less than one half. -/
namespace Talmud.SixReproachesAndTwoAdditions
open Catalog

def words : List String := ["ת\"ר", "ששה", "דברים", "גנאי", "לו", "לתלמיד", "חכם", "אל", "יצא", "כשהוא", "מבושם", "לשוק", "ואל", "יצא", "יחידי", "בלילה", "ואל", "יצא", "במנעלים", "המטולאים", "ואל", "יספר", "עם", "אשה", "בשוק", "ואל", "יסב", "בחבורה", "של", "עמי", "הארץ", "ואל", "יכנס", "באחרונה", "לבית", "המדרש", "ויש", "אומרים", "אף", "לא", "יפסיע", "פסיעה", "גסה", "ואל", "יהלך", "בקומה", "זקופה"]

def six : List Nat := [7, 12, 16, 20, 25, 31]
def extra : List Nat := [39, 43]
def transition : Nat := 36

theorem textualCase  :
    ((words.drop 1).take 3 = ["ששה", "דברים", "גנאי"] ∧
     (words.drop 31).take 3 = ["ואל", "יכנס", "באחרונה"] ∧
     (words.drop 36).take 3 = ["ויש", "אומרים", "אף"] ∧
     (words.drop 43).take 4 = ["ואל", "יהלך", "בקומה", "זקופה"]) ∧
    ((six ++ extra).Pairwise (· < ·) ∧ (six ++ extra).filter (· < transition) = six) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["אל", "יצא", "כשהוא", "מבושם"] ∧
     (words.drop 12).take 3 = ["ואל", "יצא", "יחידי"] ∧
     (words.drop 16).take 3 = ["ואל", "יצא", "במנעלים"] ∧
     (words.drop 39).take 4 = ["לא", "יפסיע", "פסיעה", "גסה"]) ∧
    (let n := ([7, 12, 16] : List Nat).length; 2*n = six.length ∧ 2*n < (six ++ extra).length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixReproachesAndTwoAdditions
