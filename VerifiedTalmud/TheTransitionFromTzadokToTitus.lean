import VerifiedTalmud.Catalog
/-! 56b:7–8. The labels track the narrative’s first day and two successive next-day markers. The two catalog entries for Tzadok share the same Hebrew label. Titus first appears in a prefixed form as the person sent. The exposition then repeats the name after the demonstrative. -/
namespace Talmud.TheTransitionFromTzadokToTitus
open Catalog

def paragraph7 : List String := ["אסוותא", "דמסיין", "ליה", "לרבי", "צדוק", "מאי", "היא", "יומא", "קמא", "אשקיוה", "מיא", "דפארי", "למחר", "מיא", "דסיפוקא", "למחר", "מיא", "דקימחא", "עד", "דרווח", "מיעיה", "פורתא", "פורתא"]
def paragraph8 : List String := ["אזל", "שדריה", "לטיטוס", "ואמר", "(דברים", "לב,", "לז)", "אי", "אלהימו", "צור", "חסיו", "בו", "זה", "טיטוס", "הרשע", "שחירף", "וגידף", "כלפי", "מעלה"]

def words : List String := paragraph7 ++ paragraph8
inductive Stage where | bran | mixture | flour deriving DecidableEq
abbrev reported := [Stage.bran,.mixture,.flour]

def inPassage (p : Person) : Bool :=
  if p = «titus» then decide ((words.drop 36).take 1 = ["טיטוס"]) else
  false

theorem textualCase  :
    (inPassage «titus» = true ∧
     (words.drop 7).take 11 = ["יומא", "קמא", "אשקיוה", "מיא", "דפארי", "למחר", "מיא", "דסיפוקא", "למחר", "מיא", "דקימחא"]) ∧
    (paragraph7.count "למחר" = 2 ∧ reported[1]? = some .mixture ∧ reported.getLast? = some .flour) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «titus» = true ∧
     (words.drop 23).take 3 = ["אזל", "שדריה", "לטיטוס"] ∧
     (words.drop 35).take 3 = ["זה", "טיטוס", "הרשע"]) ∧
    (paragraph8[2]? = some "לטיטוס" ∧ paragraph8.contains "טיטוס" = true ∧ paragraph7.contains "טיטוס" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTransitionFromTzadokToTitus
