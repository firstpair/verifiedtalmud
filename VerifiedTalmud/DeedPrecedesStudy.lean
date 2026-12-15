import VerifiedTalmud.Catalog
/-! 1:7:5. He looked at his students; the first flag marks the procession, the second that he was teaching. Rebbi Jehudah is taken as Rabbi Yehuda bar Ilai, of whom the Bavli tells the same practice. The deed comes before study: the deed takes priority 1, study 2. -/
namespace Talmud.DeedPrecedesStudy
open Catalog

def words : List String := ["רִבִּי", "יְהוּדָה", "כְּשְׁהָיָה", "רוֹאֶה", "אֶת", "הַמֵּת", "וְאֶת", "הַכַּלָּה", "מִתְקַלְּסִין", "הָיָה", "נוֹתֵן", "עֵינָיו", "בַּתַּלְמִידִים", "וְאוֹמֵר.", "הַמַעֲשֶׂה", "קוֹדֵם", "לַתַּלְמוּד."]

abbrev turnsToStudents (sawProcession teaching : Bool) : Bool := sawProcession && teaching
abbrev priority (deed study : Bool) : Nat := if deed then 1 else if study then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["כְּשְׁהָיָה", "רוֹאֶה", "אֶת", "הַמֵּת", "וְאֶת", "הַכַּלָּה"]) ∧
    (turnsToStudents true true = true ∧ turnsToStudents false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 2 = ["הַמַעֲשֶׂה", "קוֹדֵם"]) ∧
    (priority true true = 1 ∧ priority false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeedPrecedesStudy
