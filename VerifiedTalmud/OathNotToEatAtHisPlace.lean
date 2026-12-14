import VerifiedTalmud.Catalog
/-! 8:9:2. The first flag marks an oath imposed on the guest by the host himself, the second the host’s waiving of it. Rebbi Yose is taken to be the Amora, identified by project convention with rabbi-yose-b-zevida; the identification is assumed. An oath imposed by the host for his own sake can be waived by him. The guest may eat, and only the host bears the transgression of the oath he imposed. -/
namespace Talmud.OathNotToEatAtHisPlace
open Catalog

def words : List String := ["הלכה:", "הָיָה", "מְסָרֵב", "בַּחֲבֵירוֹ", "שֶׁיֹּאכַל", "אֶצְלוֹ", "כול׳.", "אָמַר", "רִבִּי", "יוֹסֵי.", "הָדָא", "אָמְרָה.", "הָהֵן", "דְּמַשְׁבַּע", "לְחַבְרֵיהּ", "דְּלָא", "יֵיכוּל.", "הָהֵן", "אוֹכֵל", "וְהָהֵן", "עֲבֵר."]

abbrev mayEat (oathImposedByHost hostWaives : Bool) := !oathImposedByHost || hostWaives

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 12).take 5 = ["הָהֵן", "דְּמַשְׁבַּע", "לְחַבְרֵיהּ", "דְּלָא", "יֵיכוּל."]) ∧
    (mayEat true true = true ∧ mayEat false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 4 = ["הָהֵן", "אוֹכֵל", "וְהָהֵן", "עֲבֵר."]) ∧
    (mayEat i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OathNotToEatAtHisPlace
