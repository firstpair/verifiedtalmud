import VerifiedTalmud.Catalog
/-! 11a:9. Being guilty, they brought a ram of the flock for their guilt (Ezra 10:19), the guilt offering of one who lies with an espoused maidservant. The flags mark an espoused maidservant and intercourse with her. Since a ram is brought only for an espoused maidservant, they had all had intercourse with espoused maidservants; other forbidden women bring no such ram. -/
namespace Talmud.RamForTheEspousedMaidservant
open Catalog

def words : List String := ["(עזרא", "י,", "יט)", "ויתנו", "ידם", "להוציא", "נשיהם", "ואשמים", "איל", "צאן", "על", "אשמתם", "אמר", "רב", "חסדא", "מלמד", "שכולן", "שפחות", "חרופות", "בעלו:"]

abbrev guiltRam (espousedMaid intercourse : Bool) : Bool := espousedMaid && intercourse

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 5 = ["ואשמים", "איל", "צאן", "על", "אשמתם"]) ∧
    (guiltRam true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 5 = ["מלמד", "שכולן", "שפחות", "חרופות", "בעלו:"]) ∧
    (guiltRam false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RamForTheEspousedMaidservant
