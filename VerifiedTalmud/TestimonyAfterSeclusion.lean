import VerifiedTalmud.Catalog
/-! 13b:1. Rabban Gamliel accepts her account. Rabbi Yehoshua requires evidence. The tests disagree precisely when her statement stands alone. For a woman making this claim, the two tests agree exactly when she brings supporting evidence. -/
namespace Talmud.TestimonyAfterSeclusion
open Catalog

def words : List String := ["או", "לחורבה", "ואמרו", "לה", "מה", "טיבו", "של", "איש", "זה", "כהן", "הוא", "ובן", "אחי", "אבא", "הוא", "רבן", "גמליאל", "ור\"א", "אומרים", "נאמנת", "רבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "אלא", "הרי", "זו", "בחזקת", "בעולה", "לנתין", "ולממזר", "עד", "שתביא", "ראיה", "לדבריה"]

def credited (statement proof : Bool) := statement || proof
def requiresEvidence (_statement proof : Bool) := proof

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 15).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 12 = ["רבן", "גמליאל", "ור\"א", "אומרים", "נאמנת", "רבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין"] ∧
     (words.drop 34).take 4 = ["עד", "שתביא", "ראיה", "לדבריה"]) ∧
    (credited s e ≠ requiresEvidence s e ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 7 = ["רבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין"] ∧
     (words.drop 34).take 4 = ["עד", "שתביא", "ראיה", "לדבריה"]) ∧
    (credited true e = requiresEvidence true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TestimonyAfterSeclusion
