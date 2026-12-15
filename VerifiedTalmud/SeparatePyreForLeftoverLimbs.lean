import VerifiedTalmud.Catalog
/-! 46a:2–3. The first flag marks limbs of a burnt-offering left from the night, the second Rabbi Meir’s view. He makes them a pyre of their own, even on Shabbat. Plain Rabbi Elazar is taken to be Rabbi Elazar ben Pedat and Rabbi Avin to be the catalog’s rabbi-avin-(ravin). The first flag marks disqualified limbs, the second leftover limbs. The separate pyre is needed only for disqualified offerings, which may not join the main pyre. -/
namespace Talmud.SeparatePyreForLeftoverLimbs
open Catalog

def paragraph2 : List String := ["א\"ר", "אלעזר", "משום", "בר", "קפרא", "אומר", "היה", "רבי", "מאיר", "איברי", "עולה", "שנתותרו", "עושה", "להן", "מערכה", "בפני", "עצמה", "וסודרן", "ואפילו", "בשבת"]
def paragraph3 : List String := ["מאי", "קמ\"ל", "תנינא", "בכל", "יום", "היו", "שם", "ארבע", "מערכות", "א\"ר", "אבין", "לא", "נצרכה", "אלא", "לפסולין"]

def words : List String := paragraph2 ++ paragraph3
abbrev separatePyre (leftover rabbiMeir : Bool) : Bool := leftover && rabbiMeir
abbrev ownPyre (disqualified leftover : Bool) : Bool := disqualified && leftover

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «bar-kappara» then decide ((words.drop 3).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 30).take 1 = ["אבין"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 9).take 8 = ["איברי", "עולה", "שנתותרו", "עושה", "להן", "מערכה", "בפני", "עצמה"]) ∧
    (separatePyre true true = true ∧ separatePyre false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 31).take 4 = ["לא", "נצרכה", "אלא", "לפסולין"]) ∧
    (ownPyre true true = true ∧ ownPyre false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SeparatePyreForLeftoverLimbs
