import VerifiedTalmud.Catalog
/-! 35a:17–18. View 0 is the first Tanna, view 1 Rabban Shimon ben Gamliel (the Mishnaic Rabban Shimon ben Gamliel II), view 2 Rabbi Meir; the flags mark a priest and his own firstborn. A priest is believed about another’s firstborn but not his own. The first flag marks a priest; Israelite shepherds are not priests. Rabbi Yoḥanan or Rabbi Elazar explains that we do not fear they lie for a swallow of the meat, so under the first Tanna they are credible whatever they own. -/
namespace Talmud.PriestShepherdsAndTheirOwnFirstborn
open Catalog

def paragraph17 : List String := ["מתני׳", "כל", "המומין", "הראויין", "לבא", "בידי", "אדם", "רועי", "ישראל", "נאמנין", "רועים", "כהנים", "אינן", "נאמנין", "רשב\"ג", "אומר", "נאמן", "הוא", "על", "של", "חבירו", "ואין", "נאמן", "על", "של", "עצמו", "ר\"מ", "אומר", "החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו:"]
def paragraph18 : List String := ["גמ׳", "ר'", "יוחנן", "ור'", "אלעזר", "חד", "אמר", "רועי", "ישראל", "בי", "כהנים", "נאמנין", "ללגימא", "לא", "חיישינן"]

def words : List String := paragraph17 ++ paragraph18
abbrev credible (view : Nat) (priest own : Bool) : Bool := if view = 0 then !priest else if view = 1 then !(priest && own) else !priest

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-meir» then decide ((words.drop 26).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 38).take 2 = ["ור'", "אלעזר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 10 = ["נאמן", "הוא", "על", "של", "חבירו", "ואין", "נאמן", "על", "של", "עצמו"]) ∧
    (credible 1 true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 47).take 3 = ["ללגימא", "לא", "חיישינן"]) ∧
    (credible 0 false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PriestShepherdsAndTheirOwnFirstborn
