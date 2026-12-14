import VerifiedTalmud.Catalog
/-! 117b:2–4. On entering the Land they may offer voluntary offerings on private altars but not obligatory ones. The flags record a voluntary offering, an obligatory one, and Rabbi Meir’s view. As obligations, so they are not offered on a private altar. -/
namespace Talmud.WhoBringsVoluntaryOfferingsOnTheBama
open Catalog

def paragraph2 : List String := ["מאי", "טעמא", "דר\"מ", "דאמר", "קרא", "(דברים", "יב,", "ח)", "לא", "תעשון", "ככל", "אשר", "אנחנו", "עושים", "פה", "היום"]
def paragraph3 : List String := ["אמר", "להן", "משה", "לישראל", "כי", "עייליתו", "לארץ", "ישרות", "תקריבו", "חובות", "לא", "תקריבו", "מנחות", "ונזירות", "ישרות", "נינהו"]
def paragraph4 : List String := ["ורבנן", "אין", "מנחה", "בבמה", "נזירות", "חובות", "נינהו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev offeredOnBama (voluntary obligatory meirView : Bool) := voluntary && (!obligatory || !meirView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["מאי", "טעמא", "דר\"מ"]) else
  if p = «moses» then decide ((words.drop 16).take 3 = ["אמר", "להן", "משה"]) else
  false

theorem textualCase (m v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «moses» = true ∧
     (words.drop 23).take 5 = ["ישרות", "תקריבו", "חובות", "לא", "תקריבו"]) ∧
    (offeredOnBama true false m = true ∧ offeredOnBama v true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

theorem consequence (o m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «moses» = true ∧
     (words.drop 36).take 3 = ["נזירות", "חובות", "נינהו"]) ∧
    (offeredOnBama false o m = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.WhoBringsVoluntaryOfferingsOnTheBama
