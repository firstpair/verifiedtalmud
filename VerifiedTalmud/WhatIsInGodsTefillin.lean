import VerifiedTalmud.Catalog
/-! 6a:20–21. God’s tefillin contain the verse who is like your people Israel, one nation in the land. The first flag records that praise of Israel; the second that Israel in turn declares God one. Israel made God a single entity through hear, O Israel, and God makes Israel a single entity in the world. The praise holds only when both sides hold. -/
namespace Talmud.WhatIsInGodsTefillin
open Catalog

def paragraph20 : List String := ["א\"ל", "רב", "נחמן", "בר", "יצחק", "לרב", "חייא", "בר", "אבין", "הני", "תפילין", "דמרי", "עלמא", "מה", "כתיב", "בהו", "א\"ל", "(דברי", "הימים", "א", "יז,", "כא)", "ומי", "כעמך", "ישראל", "גוי", "אחד", "בארץ"]
def paragraph21 : List String := ["ומי", "משתבח", "קוב\"ה", "בשבחייהו", "דישראל", "אין", "דכתיב", "(דברים", "כו,", "יז)", "את", "ה'", "האמרת", "היום", "(וכתיב)", "וה'", "האמירך", "היום", "אמר", "להם", "הקב\"ה", "לישראל", "אתם", "עשיתוני", "חטיבה", "אחת", "בעולם", "ואני", "אעשה", "אתכם", "חטיבה", "אחת", "בעולם"]

def words : List String := paragraph20 ++ paragraph21
abbrev mutualPraise (godPraisesIsrael israelDeclaresOneness : Bool) := godPraisesIsrael && israelDeclaresOneness

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 5).take 4 = ["לרב", "חייא", "בר", "אבין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 9).take 7 = ["הני", "תפילין", "דמרי", "עלמא", "מה", "כתיב", "בהו"]) ∧
    (mutualPraise true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 50).take 5 = ["אתם", "עשיתוני", "חטיבה", "אחת", "בעולם"]) ∧
    (mutualPraise g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.WhatIsInGodsTefillin
