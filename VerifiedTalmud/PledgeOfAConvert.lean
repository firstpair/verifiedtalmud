import VerifiedTalmud.Catalog
/-! 49b:10–11. The first flag marks a pledge that belonged to the convert and the second the convert’s death. The bare name Rabbah is read as Rabbah bar Naḥmani. The convert’s lien lapses at his death. Only a convert’s pledge in a Jew’s hands, after the convert dies, is open to seizure beyond the holder’s loan. -/
namespace Talmud.PledgeOfAConvert
open Catalog

def paragraph10 : List String := ["אמר", "רבה", "משכונו", "של", "ישראל", "ביד", "גר", "ומת", "הגר", "ובא", "ישראל", "אחר", "והחזיק", "בו", "מוציאין", "אותו", "מידו", "מ\"ט", "כיון", "דמית", "ליה", "גר", "פקע", "ליה", "שעבודיה"]
def paragraph11 : List String := ["משכונו", "של", "גר", "ביד", "ישראל", "ומת", "הגר", "ובא", "ישראל", "אחר", "והחזיק", "בו", "זה", "קנה", "כנגד", "מעותיו", "וזה", "קנה", "את", "השאר"]

def words : List String := paragraph10 ++ paragraph11
abbrev seizerKeeps (pledgeOfConvert convertDied : Bool) := pledgeOfConvert && convertDied

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 15 = ["משכונו", "של", "ישראל", "ביד", "גר", "ומת", "הגר", "ובא", "ישראל", "אחר", "והחזיק", "בו", "מוציאין", "אותו", "מידו"]) ∧
    (seizerKeeps false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 37).take 8 = ["זה", "קנה", "כנגד", "מעותיו", "וזה", "קנה", "את", "השאר"]) ∧
    (seizerKeeps p d = true ↔ p = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.PledgeOfAConvert
