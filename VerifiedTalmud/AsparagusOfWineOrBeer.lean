import VerifiedTalmud.Catalog
/-! 51a:10–12. The first flag marks asparagus made of wine and the second the group heart, eyes and spleen as against head, intestines and hemorrhoids. The assignment of wine to the first group follows the earlier inference that what is good for the heart is of wine. The model assigns the baraitot in order, harm from spitting to wine and harm from not spitting to beer; the paragraph itself says only “this of wine, that of beer.” Rav Ashi’s conclusion rests on the case where not spitting harms. -/
namespace Talmud.AsparagusOfWineOrBeer
open Catalog

def paragraph10 : List String := ["תני", "חדא", "ללע\"ט", "יפה", "לרמ\"ת", "קשה", "ותניא", "אידך", "לרמ\"ת", "יפה", "ללע\"ט", "קשה", "לא", "קשיא", "הא", "בדחמרא", "הא", "בדשכרא"]
def paragraph11 : List String := ["תני", "חדא", "רק", "אחריו", "לוקה", "ותניא", "אידך", "לא", "רק", "אחריו", "לוקה", "לא", "קשיא", "הא", "בדחמרא", "הא", "בדשכרא"]
def paragraph12 : List String := ["א\"ר", "אשי", "השתא", "דאמרת", "לא", "רק", "אחריו", "לוקה", "מימיו", "נזרקין", "אפילו", "בפני", "המלך:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev beneficial (ofWine heartEyesSpleen : Bool) := ofWine == heartEyesSpleen
abbrev harmed (ofWine spat : Bool) := ofWine == spat

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 36).take 3 = ["אשי", "השתא", "דאמרת"]) else
  false

theorem textualCase (w o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["לא", "קשיא", "הא", "בדחמרא", "הא", "בדשכרא"]) ∧
    (beneficial w o = true ↔ w = o) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 43).take 5 = ["מימיו", "נזרקין", "אפילו", "בפני", "המלך:"]) ∧
    (harmed w s = true ↔ w = s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.AsparagusOfWineOrBeer
