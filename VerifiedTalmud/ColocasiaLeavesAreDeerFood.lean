import VerifiedTalmud.Catalog
/-! 2:7:5. It is forbidden to sip water from colocasia leaves; the flag marks leaves that are food for deer, and such leaves may not be used. Because deer eat the leaves, they count as animal food in the Sabbatical year. Rebbi Yose here is the Amora; the project identifies him with Rabbi Yose bar Zevida (an assumption). -/
namespace Talmud.ColocasiaLeavesAreDeerFood
open Catalog

def words : List String := ["הוֹרֵי", "רִבִּי", "יוֹסֵי", "בְּאִילֵּין", "עֲלֵי", "קוֹלָקַסִּיָיא", "שֶׁאָסוּר", "לִגְמוֹת", "בָּהֶן", "מַיִם", "מִפְּנֵי", "שַׁהַצְּבָאִין", "אוֹכְלִין", "אוֹתָן."]

abbrev maySip (deerFood : Bool) : Bool := !deerFood
abbrev ruling (p : Person) (deerFood : Bool) : Bool := if p = «rabbi-yose-b-zevida» then maySip deerFood else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 6).take 4 = ["שֶׁאָסוּר", "לִגְמוֹת", "בָּהֶן", "מַיִם"]) ∧
    (maySip d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 10).take 4 = ["מִפְּנֵי", "שַׁהַצְּבָאִין", "אוֹכְלִין", "אוֹתָן."]) ∧
    (ruling «rabbi-yose-b-zevida» true = false ∧ ruling «rabbi-yose-b-zevida» d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ColocasiaLeavesAreDeerFood
