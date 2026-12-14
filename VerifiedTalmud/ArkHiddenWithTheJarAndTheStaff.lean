import VerifiedTalmud.Catalog
/-! 52b:13–15. The flags mark that the Ark is put in the house Solomon son of David built and that the Levites carry it. Once it is hidden there, there is no burden on their shoulders. items counts the Ark with what the analogies hid with it: the jar of manna (“there”), the anointing oil (“generations”) and Aaron’s staff (“safekeeping”). Rabbi Elazar is taken as Rabbi Elazar ben Pedat. -/
namespace Talmud.ArkHiddenWithTheJarAndTheStaff
open Catalog

def paragraph13 : List String := ["שנאמר", "(דברי", "הימים", "ב", "לה,", "ג)", "ויאמר", "ללוים", "המבינים", "לכל", "ישראל", "הקדושים", "לה'", "תנו", "את", "ארון", "הקודש", "בבית", "אשר", "בנה", "שלמה", "בן", "דוד", "מלך", "ישראל", "אין", "לכם", "משא", "בכתף", "עתה", "עבדו", "את", "ה'", "אלהיכם", "ואת", "עמו", "ישראל"]
def paragraph14 : List String := ["ואמר", "ר'", "אלעזר", "אתיא", "שמה", "שמה", "ואתיא", "דורות", "דורות"]
def paragraph15 : List String := ["ואתיא", "משמרת", "משמרת"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev noBurden (arkInHouse levitesCarry : Bool) : Bool := arkInHouse && !levitesCarry
abbrev hiddenWithArk : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 18).take 5 = ["אשר", "בנה", "שלמה", "בן", "דוד"]) else
  if p = «king-david» then decide ((words.drop 20).take 4 = ["שלמה", "בן", "דוד", "מלך"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 37).take 4 = ["ואמר", "ר'", "אלעזר", "אתיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 25).take 4 = ["אין", "לכם", "משא", "בכתף"]) ∧
    (noBurden true false = true ∧ noBurden a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (items : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 3 = ["ואתיא", "משמרת", "משמרת"]) ∧
    (items = 1 + hiddenWithArk → items = 4) := by
  refine ⟨by decide, ?_⟩
  unfold hiddenWithArk
  omega

end Talmud.ArkHiddenWithTheJarAndTheStaff
