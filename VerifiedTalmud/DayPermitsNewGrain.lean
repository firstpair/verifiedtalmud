import VerifiedTalmud.Catalog
/-! 1:1:22. A true flag means the omer offering is brought. The statement is reported by Rabbi Yirmeya. Read that teaching as letting the day permit only when no offering is brought. Rabbi Huna cites it as an objection. -/
namespace Talmud.DayPermitsNewGrain
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיא", "בֵּין", "בִּשְׁעַת", "הַקָּרְבָּן", "בֵּין", "שֶׁלֹּא", "בִּשְׁעַת", "הַקָּרְבָּן", "הַיּוֹם", "מַתִּיר.", "אָמַר", "רִבִּי", "הוּנָא", "מַתְנִיתָא", "דְחִזְקִיָּה", "פְלִיגָא", "עָלוֹי.", "עַד", "עֶצֶם", "הַיּוֹם", "הַזֶּה", "מְלַמֵּד", "שֶׁהַיּוֹם", "מַתִּיר.", "יָכוֹל", "אֲפִילוּ", "בִשְׁעַת", "הַקָּרְבָּן", "תַּלְמוּד", "לוֹמַר", "עַד", "הֲבִיאְכֶם", "אֶת", "קָרְבָּן", "אֱלֹהֵיכֶם.", "וְהָתַנִּינָן", "מִשֶּׁחָרַב", "בֵּית", "הַמִּקְדָּשׁ", "הִתְקִין", "רַבָּן", "יוֹחָנָן", "שֶׁיְּהֵא", "יוֹם", "הֶנֶף", "כּוּלּוֹ", "אָסוּר.", "אָמַר", "רִבִּי", "יוֹנָה", "אִיתְתָּבַת", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "וְאָמַר", "אִין", "יִסְבּוֹר", "רִבִּי", "חִזְקִיָּה", "כְּרִבִּי", "יוּדָה.", "דְּרִבִּי", "יוּדָה", "אָמַר", "וַהֲלֹא", "מִן", "הַתּוֹרָה", "אָסוּר."]

abbrev hiyyaPermits (_offeringTime : Bool) := true
abbrev hizkiyahTeaching (offeringTime : Bool) := !offeringTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 1 = ["חִיָיא"]) else
  if p = «rebbi-huna» then decide ((words.drop 16).take 1 = ["הוּנָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 53).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 64).take 1 = ["יוּדָה."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 9 = ["בֵּין", "בִּשְׁעַת", "הַקָּרְבָּן", "בֵּין", "שֶׁלֹּא", "בִּשְׁעַת", "הַקָּרְבָּן", "הַיּוֹם", "מַתִּיר."]) ∧
    (hiyyaPermits t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 4 = ["מַתְנִיתָא", "דְחִזְקִיָּה", "פְלִיגָא", "עָלוֹי."] ∧
     (words.drop 28).take 4 = ["יָכוֹל", "אֲפִילוּ", "בִשְׁעַת", "הַקָּרְבָּן"]) ∧
    (hiyyaPermits t ≠ hizkiyahTeaching t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DayPermitsNewGrain
