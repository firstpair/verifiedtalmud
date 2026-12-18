import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatIsInGodsTefillin
/-! 6a:22. The aligned exchange in 6a:20–21 identifies Rav Nahman bar Yitzhak and Rav Hiyya bar Avin. Compare the closing text directly with the earlier reply. The Shema supplies Israel’s declaration and the earlier reply supplies the praise of Israel. The imported model requires both directions. -/
namespace Talmud.OneNationAndTheTwoDeclarations
open Catalog

def words : List String := ["אתם", "עשיתוני", "חטיבה", "אחת", "בעולם", "שנאמר", "(דברים", "ו,", "ד)", "שמע", "ישראל", "ה'", "אלהינו", "ה'", "אחד", "ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם", "שנאמר", "ומי", "כעמך", "ישראל", "גוי", "אחד", "בארץ"]

abbrev response1621 := Talmud.WhatIsInGodsTefillin.paragraph20.drop 22
abbrev closing1621 := words.drop 22
abbrev praise1621 := Talmud.WhatIsInGodsTefillin.mutualPraise
def inPassage (p : Person) : Bool := [«rav-nahman-b-yitzhak»,«rav-hiyya-b-avin»].contains p

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 15).take 13 = ["ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם", "שנאמר", "ומי", "כעמך", "ישראל", "גוי", "אחד", "בארץ"]) ∧
    (closing1621 = response1621 ∧ closing1621.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 0).take 5 = ["אתם", "עשיתוני", "חטיבה", "אחת", "בעולם"] ∧
     (words.drop 15).take 6 = ["ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם"]) ∧
    (praise1621 g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.OneNationAndTheTwoDeclarations
