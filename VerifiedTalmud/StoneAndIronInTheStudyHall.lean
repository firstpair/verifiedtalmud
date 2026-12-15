import VerifiedTalmud.Catalog
/-! 30b:8. Read the material terms as metaphors for the inclination in the encounter with Torah study. Follow the two links from study to water and from water to what it wears down. -/
namespace Talmud.StoneAndIronInTheStudyHall
open Catalog

def words : List String := ["תנא", "דבי", "ר'", "ישמעאל", "בני", "אם", "פגע", "בך", "מנוול", "זה", "משכהו", "לבית", "המדרש", "אם", "אבן", "הוא", "נימוח", "ואם", "ברזל", "הוא", "מתפוצץ", "שנאמר", "(ירמיהו", "כג,", "כט)", "הלא", "כה", "דברי", "כאש", "נאם", "ה'", "וכפטיש", "יפוצץ", "סלע", "אם", "אבן", "הוא", "נימוח", "שנאמר", "(ישעיהו", "נה,", "א)", "הוי", "כל", "צמא", "לכו", "למים", "ואומר", "(איוב", "יד,", "יט)", "אבנים", "שחקו", "מים"]

abbrev studyImages := [("stone", "dissolves"), ("iron", "breaks")]
abbrev waterProof := [("study", "water"), ("water", "stone")]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 3 = ["משכהו", "לבית", "המדרש"] ∧
     (words.drop 13).take 8 = ["אם", "אבן", "הוא", "נימוח", "ואם", "ברזל", "הוא", "מתפוצץ"]) ∧
    (studyImages.lookup "stone" = some "dissolves" ∧ studyImages.lookup "iron" = some "breaks") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 42).take 5 = ["הוי", "כל", "צמא", "לכו", "למים"] ∧
     (words.drop 51).take 3 = ["אבנים", "שחקו", "מים"]) ∧
    (((waterProof.lookup "study").bind (fun x => waterProof.lookup x)) = some "stone") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneAndIronInTheStudyHall
