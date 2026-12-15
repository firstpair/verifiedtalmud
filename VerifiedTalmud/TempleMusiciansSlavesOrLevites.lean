import VerifiedTalmud.Catalog
/-! 51a:1–2. The flags mark that the family is one he lists (Beit HaPegarim, Beit Tzipparya, Emmaus) and that its daughters married priests. Such families had fit lineage. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. The flags mark that the essence of the song is the instrument and that the person played an instrument. Then the player must be a Levite; Rabbi Meir, who says they were slaves, holds the essence is the voice. -/
namespace Talmud.TempleMusiciansSlavesOrLevites
open Catalog

def paragraph1 : List String := ["כתנאי", "(דתניא)", "עבדי", "כהנים", "היו", "דברי", "ר'", "מאיר", "רבי", "יוסי", "אומר", "משפחת", "בית", "הפגרים", "ומשפחת", "בית", "ציפריא", "ומאמאום", "היו", "שהיו", "משיאין", "לכהונה"]
def paragraph2 : List String := ["ר'", "חנינא", "בן", "אנטיגנוס", "אומר", "לוים", "היו", "מאי", "לאו", "בהא", "קא", "מיפלגי", "דמאן", "דאמר", "עבדים", "היו", "קסבר", "עיקר", "שירה", "בפה", "ומאן", "דאמר", "לוים", "היו", "קסבר", "עיקר", "שירה", "בכלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitForPriesthood (familyListed marriedIntoPriests : Bool) : Bool := familyListed && marriedIntoPriests
abbrev levitesRequired (essenceInInstrument playsInstrument : Bool) : Bool := essenceInInstrument && playsInstrument

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 23).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 19).take 3 = ["שהיו", "משיאין", "לכהונה"]) ∧
    (fitForPriesthood f m = true ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (e p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 42).take 8 = ["ומאן", "דאמר", "לוים", "היו", "קסבר", "עיקר", "שירה", "בכלי"]) ∧
    (levitesRequired e p = true ↔ e = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.TempleMusiciansSlavesOrLevites
