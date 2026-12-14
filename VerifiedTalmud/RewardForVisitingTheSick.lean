import VerifiedTalmud.Catalog
/-! 40a:4–6. The first flag marks visiting, the second that the one visited is ill, as dal in the verse means ill. The verse promises deliverance to one who considers the dal. The first flag marks counsellors who heal, as Naaman’s servants led him to be cured of leprosy; the second counsellors who divide, as Rehoboam’s split his kingdom. He is granted the first kind only. -/
namespace Talmud.RewardForVisitingTheSick
open Catalog

def paragraph4 : List String := ["אמר", "רב", "כל", "המבקר", "את", "החולה", "ניצול", "מדינה", "של", "גיהנם", "שנאמר", "(תהלים", "מא,", "ב)", "אשרי", "משכיל", "אל", "דל", "ביום", "רעה", "ימלטהו", "י\"י", "אין", "דל", "אלא", "חולה", "שנאמר", "(ישעיהו", "לח,", "יב)", "מדלה", "יבצעני", "אי", "נמי", "מן", "הדין", "קרא", "(שמואל", "ב", "יג,", "ד)", "מדוע", "אתה", "ככה", "דל", "בן", "המלך", "בבקר", "בבקר", "וגו'", "אין", "רעה", "אלא", "גיהנם", "שנאמר", "(משלי", "טז,", "ד)", "כל", "פעל", "י\"י", "למענהו", "וגם", "רשע", "ליום", "רעה"]
def paragraph5 : List String := ["ואם", "ביקר", "מה", "שכרו", "מה", "שכרו", "כדאמר", "ניצול", "מדינה", "של", "גיהנם", "אלא", "מה", "שכרו", "בעוה\"ז"]
def paragraph6 : List String := ["(תהלים", "מא,", "ג)", "י\"י", "ישמרהו", "ויחייהו", "ואושר", "בארץ", "ואל", "תתנהו", "בנפש", "אויביו", "יי'", "ישמרהו", "מיצר", "הרע", "ויחייהו", "מן", "היסורין", "ואושר", "בארץ", "שיהו", "הכל", "מתכבדין", "בו", "ואל", "תתנהו", "בנפש", "אויביו", "שיזדמנו", "לו", "רועים", "כנעמן", "שריפו", "את", "צרעתו", "ואל", "יזדמנו", "לו", "ריעים", "כרחבעם", "שחילקו", "את", "מלכותו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev spared (visited ill : Bool) : Bool := visited && ill
abbrev goodCounsel (heals divides : Bool) : Bool := heals && !divides

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["אמר", "רב", "כל", "המבקר"]) else
  if p = «naaman» then decide ((words.drop 112).take 2 = ["רועים", "כנעמן"]) else
  if p = «rehoboam» then decide ((words.drop 120).take 2 = ["ריעים", "כרחבעם"]) else
  false

theorem textualCase (v i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «naaman» = true ∧
     inPassage «rehoboam» = true ∧
     (words.drop 6).take 4 = ["ניצול", "מדינה", "של", "גיהנם"]) ∧
    (spared true true = true ∧ (spared v i = true → v = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases i <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «naaman» = true ∧
     inPassage «rehoboam» = true ∧
     (words.drop 117).take 5 = ["ואל", "יזדמנו", "לו", "ריעים", "כרחבעם"]) ∧
    (goodCounsel true false = true ∧ goodCounsel h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RewardForVisitingTheSick
