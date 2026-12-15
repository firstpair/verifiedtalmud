import VerifiedTalmud.Catalog
/-! 174a:2. The flags mark a ruling taught in our Mishna and one of the listed exceptions. Rabba bar Ḥana in Rabbi Yoḥanan’s name: wherever he taught in our Mishna, the halakha follows him. The Mishna’s Rabban Shimon ben Gamliel is taken as the second, father of Rabbi Yehuda HaNasi. Three: the guarantor, the case in Tzaidan, and the last evidence. -/
namespace Talmud.ThreeExceptionsToRabbanShimon
open Catalog

def words : List String := ["אמר", "רבה", "בר", "חנה", "אמר", "ר'", "יוחנן", "כל", "מקום", "ששנה", "רשב\"ג", "במשנתנו", "הלכה", "כמותו", "חוץ", "מערב", "וצידון", "וראיה", "אחרונה"]

abbrev exceptions : Nat := 3
abbrev halakhaFollows (inOurMishna isException : Bool) : Bool := inOurMishna && !isException

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-hanah» then decide ((words.drop 1).take 3 = ["רבה", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 3 = ["כל", "מקום", "ששנה"]) ∧
    (halakhaFollows true false = true ∧ halakhaFollows false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 5 = ["חוץ", "מערב", "וצידון", "וראיה", "אחרונה"]) ∧
    (exceptions = 3 ∧ halakhaFollows true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeExceptionsToRabbanShimon
