import VerifiedTalmud.Catalog
/-! 27a:22–24. Track woven baskets, colored glass and covered faces respectively. True means the practice previously associated with the poor. Allow the three changes independently. Identical treatment requires all three changes. -/
namespace Talmud.EqualPracticesInTheHouseOfMourning
open Catalog

def paragraph22 : List String := ["גמ׳", "תנו", "רבנן", "בראשונה", "היו", "מוליכין", "בבית", "האבל", "עשירים", "בקלתות", "של", "כסף", "ושל", "זהב", "ועניים", "בסלי", "נצרים", "של", "ערבה", "קלופה", "והיו", "עניים", "מתביישים", "התקינו", "שיהו", "הכל", "מביאין", "בסלי", "נצרים", "של", "ערבה", "קלופה", "מפני", "כבודן", "של", "עניים"]
def paragraph23 : List String := ["תנו", "רבנן", "בראשונה", "היו", "משקין", "בבית", "האבל", "עשירים", "בזכוכית", "לבנה", "ועניים", "בזכוכית", "צבועה", "והיו", "עניים", "מתביישין", "התקינו", "שיהו", "הכל", "משקין", "בזכוכית", "צבועה", "מפני", "כבודן", "של", "עניים"]
def paragraph24 : List String := ["בראשונה", "היו", "מגלין", "פני", "עשירים", "ומכסין", "פני", "עניים", "מפני", "שהיו", "מושחרין", "פניהן", "מפני", "בצורת", "והיו", "עניים", "מתביישין", "התקינו", "שיהו", "מכסין", "פני", "הכל", "מפני", "כבודן", "של", "עניים"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev commonForm (wealthy reform : Bool) := !wealthy || reform
abbrev practice (wealthy baskets cups covers : Bool) := (commonForm wealthy baskets,commonForm wealthy cups,commonForm wealthy covers)

theorem textualCase (w : Bool) :
    ((words.drop 23).take 9 = ["התקינו", "שיהו", "הכל", "מביאין", "בסלי", "נצרים", "של", "ערבה", "קלופה"] ∧
     (words.drop 52).take 6 = ["התקינו", "שיהו", "הכל", "משקין", "בזכוכית", "צבועה"]) ∧
    (practice w true true false = (true,true,!w)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b c f : Bool) :
    ((words.drop 79).take 9 = ["התקינו", "שיהו", "מכסין", "פני", "הכל", "מפני", "כבודן", "של", "עניים"]) ∧
    (practice true b c f = practice false b c f ↔ b = true ∧ c = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> cases f <;> decide

end Talmud.EqualPracticesInTheHouseOfMourning
