import VerifiedTalmud.Catalog
/-! 101a:6–7. The first flag marks that both possible fathers are in one priestly watch, the second one patrilineal family. He goes to each watch and is pushed away. The flags are as before. If both are of one watch and one family, he takes one share. -/
namespace Talmud.SharesOfAPriestOfUncertainFather
open Catalog

def paragraph6 : List String := ["ואם", "היו", "שניהם", "במשמר", "כו':", "מאי", "שנא", "שני", "משמרות", "דלא", "דאזיל", "להא", "משמרה", "ומדחו", "ליה", "ואזיל", "להא", "משמרה", "ומדחו", "ליה", "משמר", "אחד", "נמי", "אזיל", "להאי", "בית", "אב", "ומדחו", "ליה"]
def paragraph7 : List String := ["אמר", "רב", "פפא", "הכי", "קאמר", "אם", "היו", "שניהם", "משמר", "אחד", "ובית", "אב", "אחד", "נוטל", "חלק", "אחד:"]

def words : List String := paragraph6 ++ paragraph7
abbrev shares (sameWatch sameFamily : Bool) : Nat := if sameWatch && sameFamily then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 4 = ["אמר", "רב", "פפא", "הכי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 5 = ["דאזיל", "להא", "משמרה", "ומדחו", "ליה"]) ∧
    (shares false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 34).take 11 = ["אם", "היו", "שניהם", "משמר", "אחד", "ובית", "אב", "אחד", "נוטל", "חלק", "אחד:"]) ∧
    (shares true true = 1 ∧ shares true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharesOfAPriestOfUncertainFather
