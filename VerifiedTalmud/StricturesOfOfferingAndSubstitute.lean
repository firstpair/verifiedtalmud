import VerifiedTalmud.Catalog
/-! 50b:8–9. The first flag marks a substitute, the second an offering of the community. The offering, of an individual or of the community alike, can make a substitute; a substitute cannot. The first flag marks a substitute, the second a permanent blemish. The sanctity of a substitute takes effect even on an animal with a permanent blemish; an initial consecration of such an animal does not confer that sanctity. -/
namespace Talmud.StricturesOfOfferingAndSubstitute
open Catalog

def paragraph8 : List String := ["ת\"ש", "חומר", "בזבח", "מבתמורה", "וחומר", "בתמורה", "מבזבח", "חומר", "בזבח", "שהזבח", "נוהג", "ביחיד", "כבצבור", "ודוחה", "את", "השבת", "ואת", "הטומאה", "ועושה", "תמורה", "מה", "שאין", "כן", "בתמורה"]
def paragraph9 : List String := ["חומר", "בתמורה", "מבזבח", "שהתמורה", "חלה", "על", "בעל", "מום", "קבוע", "ואינה", "יוצאה", "לחולין", "ליגזז", "וליעבד", "משא\"כ", "בזבח"]

def words : List String := paragraph8 ++ paragraph9
abbrev makesSubstitute (isSubstitute : Bool) (community : Bool) := !isSubstitute
abbrev takesOnBlemished (isSubstitute permanentBlemish : Bool) := isSubstitute || !permanentBlemish

theorem textualCase  :
    ((words.drop 18).take 6 = ["ועושה", "תמורה", "מה", "שאין", "כן", "בתמורה"]) ∧
    (makesSubstitute false true = true ∧ makesSubstitute false false = true ∧ makesSubstitute true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 27).take 6 = ["שהתמורה", "חלה", "על", "בעל", "מום", "קבוע"]) ∧
    (takesOnBlemished true b = true ∧ takesOnBlemished false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StricturesOfOfferingAndSubstitute
