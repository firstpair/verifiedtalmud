import VerifiedTalmud.Catalog
/-! 47b:16–19. The first flag marks a freed slave and the second the view of Rabbi Shimon ben Elazar. The source exempting the freed slave from acceptance follows Rabbi Shimon ben Elazar, the mishna the Rabbis. The first flag marks that she accepted the commandments and the second Rabbi Shimon ben Elazar’s view. The Rabbis require acceptance; he lets the master compel her immersion as a maidservant. -/
namespace Talmud.ConvertAndFreedSlaveAcceptCommandments
open Catalog

def paragraph16 : List String := ["אחד", "גר", "ואחד", "עבד", "משוחרר:", "קסלקא", "דעתך", "לקבל", "עליו", "עול", "מצות", "ורמינהו", "במה", "דברים", "אמורים", "בגר", "אבל", "בעבד", "משוחרר", "אין", "צריך", "לקבל"]
def paragraph17 : List String := ["אמר", "רב", "ששת", "לא", "קשיא", "הא", "ר\"ש", "בן", "אלעזר", "הא", "רבנן"]
def paragraph18 : List String := ["דתניא", "(דברים", "כא,", "יג)", "ובכתה", "את", "אביה", "ואת", "אמה", "וגו'", "בד\"א", "שלא", "קבלה", "עליה", "אבל", "קבלה", "עליה", "מטבילה", "ומותר", "בה", "מיד"]
def paragraph19 : List String := ["ר\"ש", "בן", "אלעזר", "אומר", "אע\"פ", "שלא", "קבלה", "עליה", "כופה", "ומטבילה", "לשם", "שפחות", "וחוזר", "ומטבילה", "לשם", "שחרור", "ומשחררה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev needsAcceptance (freedSlave shimonBElazar : Bool) := !(freedSlave && shimonBElazar)
abbrev mayImmerse (accepted shimonBElazar : Bool) := accepted || shimonBElazar

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 22).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 55).take 3 = ["בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 25).take 3 = ["לא", "קשיא", "הא"]) ∧
    (needsAcceptance true s = !s ∧ needsAcceptance false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 62).take 4 = ["כופה", "ומטבילה", "לשם", "שפחות"]) ∧
    (mayImmerse false s = s ∧ mayImmerse true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConvertAndFreedSlaveAcceptCommandments
