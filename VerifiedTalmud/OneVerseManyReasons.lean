import VerifiedTalmud.Catalog
/-! 34a:12–13. One verse yields several reasons, but one reason does not come from several verses; the school of Rabbi Yishmael learns the same from the hammer that splits the rock. The mishna’s “the altar sanctifies what is fit for it”, which the Tannaim derive from two verses; a single reason resting on two verses is the excluded case. -/
namespace Talmud.OneVerseManyReasons
open Catalog

def paragraph12 : List String := ["מנהני", "מילי", "אמר", "אביי", "דאמר", "קרא", "(תהלים", "סב,", "יב)", "אחת", "דבר", "אלהים", "שתים", "זו", "שמעתי", "כי", "עז", "לאלהים", "מקרא", "אחד", "יוצא", "לכמה", "טעמים", "ואין", "טעם", "אחד", "יוצא", "מכמה", "מקראות", "דבי", "ר'", "ישמעאל", "תנא", "(ירמיהו", "כג,", "כט)", "וכפטיש", "יפוצץ", "סלע", "מה", "פטיש", "זה", "מתחלק", "לכמה", "ניצוצות", "אף", "מקרא", "אחד", "יוצא", "לכמה", "טעמים"]
def paragraph13 : List String := ["היכי", "דמי", "טעם", "אחד", "משני", "מקראות", "אמר", "רב", "זביד", "כדתנן", "מזבח", "מקדש", "את", "הראוי", "לו"]

def words : List String := paragraph12 ++ paragraph13
abbrev validDerivation (verses reasons : Nat) : Prop := verses ≤ 1 ∨ reasons ≥ verses

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 31).take 2 = ["ישמעאל", "תנא"]) else
  if p = «rav-zevid» then decide ((words.drop 57).take 3 = ["אמר", "רב", "זביד"]) else
  false

theorem textualCase (v r : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 18).take 11 = ["מקרא", "אחד", "יוצא", "לכמה", "טעמים", "ואין", "טעם", "אחד", "יוצא", "מכמה", "מקראות"]) ∧
    ((v = 1 → validDerivation v r) ∧ (v ≥ 2 → r = 1 → ¬ validDerivation v r)) := by
  refine ⟨by decide, ?_⟩
  unfold validDerivation
  omega

theorem consequence (r : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 61).take 5 = ["מזבח", "מקדש", "את", "הראוי", "לו"]) ∧
    (r = 1 → ¬ validDerivation 2 r) := by
  refine ⟨by decide, ?_⟩
  unfold validDerivation
  omega

end Talmud.OneVerseManyReasons
