import VerifiedTalmud.Catalog
/-! 35a:16–17. The flags mark improper intent concerning the main part, concerning the secondary part, and whether the part judged is the main one. Intent concerning the offering renders the fetus piggul; intent concerning the fetus does not render the offering piggul. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. Intent concerning the portions, which are the main part, renders the bulls piggul; intent concerning the bulls does not render the portions piggul. -/
namespace Talmud.PiggulSpreadsFromTheMainPart
open Catalog

def paragraph16 : List String := ["גמ׳", "אמר", "רבי", "אלעזר", "פיגל", "בזבח", "נתפגל", "השליל", "בשליל", "לא", "נתפגל", "הזבח", "פיגל", "באלל", "נתפגלה", "מוראה", "במוראה", "לא", "נתפגל", "אלל"]
def paragraph17 : List String := ["פיגל", "באימורין", "נתפגלו", "פרים", "בפרים", "לא", "נתפגלו", "אימורים"]

def words : List String := paragraph16 ++ paragraph17
abbrev piggulOf (intentOnMain intentOnSecondary partIsMain : Bool) : Bool := intentOnMain || (intentOnSecondary && !partIsMain)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 4 = ["אמר", "רבי", "אלעזר", "פיגל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 8 = ["פיגל", "בזבח", "נתפגל", "השליל", "בשליל", "לא", "נתפגל", "הזבח"]) ∧
    (piggulOf true s false = true ∧ piggulOf false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 4 = ["פיגל", "באימורין", "נתפגלו", "פרים"]) ∧
    (piggulOf true s false = true ∧ piggulOf false true true = false ∧ piggulOf true s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PiggulSpreadsFromTheMainPart
