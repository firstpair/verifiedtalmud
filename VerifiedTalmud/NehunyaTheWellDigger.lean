import VerifiedTalmud.Catalog
/-! 50a:18–19. The first flag marks digging for foundations, the second an owner of the pit. The latter clause speaks of one who digs for foundations, and all agree he is exempt. If he dug or opened it and handed it to the public he is exempt; if he did not hand it over he is liable. So did Neḥunya the ditch digger, who dug wells and handed them to the public. -/
namespace Talmud.NehunyaTheWellDigger
open Catalog

def paragraph18 : List String := ["אמר", "לך", "בחופר", "לאושין", "ודברי", "הכל:"]
def paragraph19 : List String := ["ת\"ר", "חפר", "ופתח", "ומסר", "לרבים", "פטור", "חפר", "ופתח", "ולא", "מסר", "לרבים", "חייב", "וכן", "מנהגו", "של", "נחוניא", "חופר", "בורות", "שיחין", "ומערות", "שהיה", "חופר", "ופותח", "ומוסר", "לרבים", "וכששמעו", "חכמים", "בדבר", "אמרו", "קיים", "זה", "הלכה", "זו", "הלכה", "זו", "ותו", "לא", "אלא", "אימא", "אף", "הלכה", "זו:"]

def words : List String := paragraph18 ++ paragraph19
abbrev liablePit (forFoundations owner : Bool) : Bool := owner && !forFoundations
abbrev liableWell (dug handedToPublic : Bool) : Bool := dug && !handedToPublic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehunya-the-well-digger» then decide ((words.drop 21).take 2 = ["נחוניא", "חופר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-nehunya-the-well-digger» = true ∧
     (words.drop 0).take 4 = ["אמר", "לך", "בחופר", "לאושין"]) ∧
    (liablePit true o = false ∧ liablePit false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-nehunya-the-well-digger» = true ∧
     (words.drop 7).take 5 = ["חפר", "ופתח", "ומסר", "לרבים", "פטור"]) ∧
    (liableWell true true = false ∧ liableWell true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NehunyaTheWellDigger
