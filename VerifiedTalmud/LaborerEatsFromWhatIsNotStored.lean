import VerifiedTalmud.Catalog
/-! 1:4:8. The first flag says it is harvested at one time, the second that it is stored. Both are needed. The first flag says the crop is stored, the second that it is growing produce. “You may pluck ears with your hand” lets him eat even from what is not stored. -/
namespace Talmud.LaborerEatsFromWhatIsNotStored
open Catalog

def words : List String := ["כְּמָה", "דְּתֵימַר", "גַּבֵּי", "קָצִיר", "דָּבָר", "שֶׁלְּקִיטָתוֹ", "כְּאַחַת", "וְחַיָיב", "בְּפֵיאָה", "וְאָמַר", "אַף", "בְּפוֹעֵל", "כָּךְ", "אָמַר", "רִבִּי", "יוֹנָה", "שַׁנְיָיה", "הוּא", "דִּכְתִיב", "וְקָטַפְתָּ", "מְלִילוֹת", "בְּיָדְךָ", "אֲפִילוּ", "מִדָּבָר", "שֶׁאֵינוֹ", "לְקִיּיוּם."]

abbrev subjectToPeah (atOnce stored : Bool) : Bool := atOnce && stored
abbrev laborerEats (stored growing : Bool) : Bool := growing || stored

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 4).take 5 = ["דָּבָר", "שֶׁלְּקִיטָתוֹ", "כְּאַחַת", "וְחַיָיב", "בְּפֵיאָה"]) ∧
    (subjectToPeah true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 22).take 3 = ["אֲפִילוּ", "מִדָּבָר", "שֶׁאֵינוֹ"]) ∧
    (laborerEats false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborerEatsFromWhatIsNotStored
