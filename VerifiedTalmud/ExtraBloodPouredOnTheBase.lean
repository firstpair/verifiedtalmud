import VerifiedTalmud.Catalog
/-! 37a:1–2. The first flag marks an offering with four placements, the second the extra word that includes all. The verse “And the blood of your offerings shall be poured” is read as including all; the Gemara answers that the derivation is from Rabbi Yehuda HaNasi’s baraita. The verse taught the base only for offerings with four placements; the extra word extends it to all blood. -/
namespace Talmud.ExtraBloodPouredOnTheBase
open Catalog

def paragraph1 : List String := ["מנין", "לכל", "הדמים", "שטעונים", "מתן", "דם", "ליסוד", "ת\"ל", "ודם", "זבחיך", "ישפך", "נפקא", "ליה", "מדרבי", "דתניא", "רבי", "אומר", "(ויקרא", "ה,", "ט)", "והנשאר", "בדם", "ימצה", "שאין", "ת\"ל", "בדם", "ומה", "ת\"ל", "בדם"]
def paragraph2 : List String := ["לפי", "שלא", "למדנו", "אלא", "לניתנין", "מתן", "ד'", "שטעונין", "מתן", "דמים", "ליסוד", "שאר", "דמים", "מנין", "ת\"ל", "והנשאר", "בדם", "ימצה", "שאין", "ת\"ל", "בדם", "ומה", "ת\"ל", "בדם", "לימד", "על", "כל", "הדמים", "שטעונין", "מתן", "דמים", "ליסוד"]

def words : List String := paragraph1 ++ paragraph2
abbrev baseRequired (fourPlacements extraWord : Bool) : Bool := fourPlacements || extraWord
abbrev learnedFor (placements : Nat) (extraWord : Bool) : Bool := placements = 4 || extraWord

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 3 = ["ודם", "זבחיך", "ישפך"]) ∧
    (baseRequired f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 7 = ["לפי", "שלא", "למדנו", "אלא", "לניתנין", "מתן", "ד'"]) ∧
    (learnedFor 4 false = true ∧ learnedFor 1 false = false ∧ learnedFor 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtraBloodPouredOnTheBase
