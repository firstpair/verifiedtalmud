import VerifiedTalmud.Catalog
/-! 10a:6–8. View 0 is the first tanna, 1 Rabbi Elazar, 2 Rabban Shimon ben Gamliel; the flag marks a mitzva the Samaritans have adopted. The first tanna permits the matza; Rabbi Elazar forbids it, as Samaritans are not expert in the details of mitzvot. The tanna named רבי אלעזר here is left unnamed, since the paragraph does not settle whether he is Rabbi Eliezer or Rabbi Elazar. Any mitzva the Samaritans have adopted they keep more meticulously than Jews, so they are trusted exactly where they keep the mitzva. Since the mishna fits none of the three views as such, the Gemara must explain it. This is the Tanna Rabban Shimon ben Gamliel II of the baraita. -/
namespace Talmud.SamaritanMatzaAndTheirWitnesses
open Catalog

def paragraph6 : List String := ["גמ׳", "מני", "מתני'", "לא", "ת\"ק", "ולא", "ר\"א", "ולא", "רבן", "שמעון", "בן", "גמליאל"]
def paragraph7 : List String := ["דתניא", "מצת", "כותי", "מותרת", "ואדם", "יוצא", "בה", "ידי", "חובתו", "בפסח", "רבי", "אלעזר", "אוסר", "לפי", "שאין", "בקיאין", "בדקדוקי", "מצות", "רשב\"ג", "אומר", "כל", "מצוה", "שהחזיקו", "בה", "כותים", "הרבה", "מדקדקין", "בה", "יותר", "מישראל"]
def paragraph8 : List String := ["מני", "אי", "ת\"ק", "אפילו", "שאר", "שטרות", "נמי", "אי", "רבי", "אלעזר", "אפילו", "גט", "אשה", "נמי", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev samaritanTrusted (view : Nat) (keptMitzva : Bool) : Bool := if view = 0 then true else if view = 1 then false else keptMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 24).take 6 = ["אוסר", "לפי", "שאין", "בקיאין", "בדקדוקי", "מצות"]) ∧
    (samaritanTrusted 0 m = true ∧ samaritanTrusted 1 m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 10 = ["כל", "מצוה", "שהחזיקו", "בה", "כותים", "הרבה", "מדקדקין", "בה", "יותר", "מישראל"]) ∧
    (samaritanTrusted 2 m = m ∧ samaritanTrusted 2 true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SamaritanMatzaAndTheirWitnesses
