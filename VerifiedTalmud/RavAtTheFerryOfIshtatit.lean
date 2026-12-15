import VerifiedTalmud.Catalog
/-! 95a:12. The flags mark explicit statement and inference. Rav’s ruling was not said explicitly but inferred from an incident; either way it is attributed to him. The flags mark that the meat left one’s sight and that it was watched. The inferred ruling, per the English, is that meat lost from sight is forbidden; the incident itself continues on the next page. -/
namespace Talmud.RavAtTheFerryOfIshtatit
open Catalog

def words : List String := ["והא", "דרב", "לאו", "בפירוש", "אתמר", "אלא", "מכללא", "אתמר", "דרב", "הוה", "יתיב", "אמברא", "דאישתטית", "חזיא", "לההוא", "גברא", "דהוה", "קא"]

abbrev statedBy (explicit inferred : Bool) : Bool := explicit || inferred
abbrev hiddenMeatForbidden (lostFromSight watched : Bool) : Bool := lostFromSight && !watched

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 3 = ["דרב", "הוה", "יתיב"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["לאו", "בפירוש", "אתמר", "אלא", "מכללא", "אתמר"]) ∧
    (statedBy false true = true ∧ statedBy false false = false ∧ statedBy true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["דרב", "הוה", "יתיב", "אמברא", "דאישתטית"]) ∧
    (hiddenMeatForbidden true false = true ∧ hiddenMeatForbidden l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RavAtTheFerryOfIshtatit
