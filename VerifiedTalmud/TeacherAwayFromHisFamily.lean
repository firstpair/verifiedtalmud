import VerifiedTalmud.Catalog
/-! 4:11:4. The teaching is cited in the name of a tanna written רבי אלעזר, who is not identified here. The flags are the three grounds: a bachelor, a woman, and a man whose wife and children are elsewhere. -/
namespace Talmud.TeacherAwayFromHisFamily
open Catalog

def words : List String := ["פִּיסְקָא.", "וְלֹא", "יְלַמֵּד", "רַוָוק", "סוֹפְרִים", "וְלֹא", "תְלַמֵּד", "אִשָּׁה", "סוֹפְרִים", "כול׳.", "תַּנֵּי.", "רִבִּי", "אֱלִעֶזֶר", "אוֹמֵר.", "אַף", "מִי", "שֶׁיֵּשׁ", "לוֹ", "אִשָּׁה", "וּבָנִים", "וְאֵינָן", "עִמּוֹ", "בְאוֹתוֹ", "מָקוֹם", "לֹא", "יְלַמֵּד", "סוֹפְרִים.", "רִבִּי", "יוּדָן", "בֵּירִבִּי", "יִשְׁמָעֵאל", "עֲבַד", "חַד", "מַתְנַיָין", "הָכֵן."]

abbrev mayTeach (married familyWithHim : Bool) := married && familyWithHim
abbrev barred (bachelor woman awayFromFamily : Bool) := bachelor || woman || awayFromFamily

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yudan-b-rebbi-ismael» then decide ((words.drop 27).take 4 = ["רִבִּי", "יוּדָן", "בֵּירִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-yudan-b-rebbi-ismael» = true ∧
     (words.drop 20).take 6 = ["וְאֵינָן", "עִמּוֹ", "בְאוֹתוֹ", "מָקוֹם", "לֹא", "יְלַמֵּד"]) ∧
    (mayTeach true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-yudan-b-rebbi-ismael» = true ∧
     (words.drop 31).take 3 = ["עֲבַד", "חַד", "מַתְנַיָין"]) ∧
    (barred false false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TeacherAwayFromHisFamily
