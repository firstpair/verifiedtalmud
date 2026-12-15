import VerifiedTalmud.Catalog
/-! 5:1:6. The flags mark that the priest uses his own hand and that it is full. Even one whose hand held four qab takes by his own hand. The high priests called Ben Qimḥit and Ben Gamla are left unnamed: the catalog entries do not settle which priests are meant. The large hand held about four qab, the small one only two olives; both measures are positive and each is valid for its priest. -/
namespace Talmud.BigHandAndSmallHand
open Catalog

def words : List String := ["הַגָּדוֹל", "לְפִי", "גוֹדְלוֹ.", "אֲפִילוּ", "כְּבֶן", "קִמְחִית", "שֶׁהָיְתָה", "יָדוֹ", "מַחֲזֶקֶת", "כְּאַרְבָּעַת", "קַבִּין.", "וְהַקָּטָן", "לְפִי", "קוֹטְנוֹ.", "אֲפִילוּ", "כְּבֶן", "גַּמְלָא", "שֶׁלֹּא", "הָיתָה", "יָדוֹ", "מַחֲזֶקֶת", "אֶלָּא", "כִשְׁנֵי", "זֵתִים."]

abbrev validHandful (ownHand fullHand : Bool) : Bool := ownHand && fullHand
abbrev compare (bigQab smallOlives : Nat) : Bool := bigQab > 0 && smallOlives > 0

theorem textualCase (f : Bool) :
    ((words.drop 6).take 5 = ["שֶׁהָיְתָה", "יָדוֹ", "מַחֲזֶקֶת", "כְּאַרְבָּעַת", "קַבִּין."]) ∧
    (validHandful true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 17).take 7 = ["שֶׁלֹּא", "הָיתָה", "יָדוֹ", "מַחֲזֶקֶת", "אֶלָּא", "כִשְׁנֵי", "זֵתִים."]) ∧
    (compare 4 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BigHandAndSmallHand
