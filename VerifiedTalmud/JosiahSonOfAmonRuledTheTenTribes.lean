import VerifiedTalmud.Catalog
/-! 14b:8. The flags mark a king of Judah and his acting against the altar at Bethel in the kingdom of Israel. A Judean king could do so only if he ruled there. The flags mark the harvest appointed for Judah and the return of My people’s captivity. Rav Naḥman (taken as Rav Naḥman bar Ya’akov, the usual plain Rav Naḥman) reads Hosea as showing that the tribes returned. -/
namespace Talmud.JosiahSonOfAmonRuledTheTenTribes
open Catalog

def words : List String := ["ויאשיהו", "בן", "אמון", "מלך", "עליהן", "דכתיב", "(מלכים", "ב", "כג,", "יז)", "ויאמר", "מה", "הציון", "הלז", "אשר", "אני", "רואה", "ויאמרו", "אליו", "אנשי", "העיר", "הקבר", "איש", "האלהים", "אשר", "בא", "מיהודה", "ויקרא", "את", "הדברים", "האלה", "אשר", "עשית", "על", "המזבח", "בבית", "אל", "וכי", "מה", "טיבו", "של", "יאשיהו", "על", "המזבח", "בבית", "אל", "אלא", "מלמד", "שיאשיהו", "מלך", "עליהן", "רב", "נחמן", "אמר", "מהכא", "(הושע", "ו,", "יא)", "גם", "יהודה", "שת", "קציר", "לך", "בשובי", "שבות", "עמי"]

abbrev ruledTenTribes (kingOfJudah actedAtBethel : Bool) := kingOfJudah && actedAtBethel
abbrev tribesReturned (harvestForJudah returnOfCaptivity : Bool) := harvestForJudah && returnOfCaptivity

def inPassage (p : Person) : Bool :=
  if p = «josiah» then decide ((words.drop 0).take 1 = ["ויאשיהו"]) else
  if p = «amon» then decide ((words.drop 2).take 1 = ["אמון"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 51).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «amon» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 9 = ["וכי", "מה", "טיבו", "של", "יאשיהו", "על", "המזבח", "בבית", "אל"]) ∧
    (ruledTenTribes true true = true ∧ ruledTenTribes k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (h r : Bool) :
    (inPassage «josiah» = true ∧
     inPassage «amon» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 58).take 8 = ["גם", "יהודה", "שת", "קציר", "לך", "בשובי", "שבות", "עמי"]) ∧
    (tribesReturned true true = true ∧ tribesReturned h false = false ∧ tribesReturned false r = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.JosiahSonOfAmonRuledTheTenTribes
