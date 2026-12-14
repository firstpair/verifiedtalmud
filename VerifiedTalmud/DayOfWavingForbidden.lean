import VerifiedTalmud.Catalog
/-! 1:1:21. The first flag marks that the Temple stands, the second that the ‘omer has been offered. Without the Temple, new grain is forbidden all the day of waving. The first flag marks a prohibition from the Torah, the second the concern for those far away who cannot know when the day is over. If it is only rabbinic, is there an enactment on top of an enactment? Rebbi Yose ben Rebbi Abun: because of the distant ones. -/
namespace Talmud.DayOfWavingForbidden
open Catalog

def words : List String := ["וְהָתַנִּינָן", "מִשֶּׁחָרַב", "בֵּית", "הַמִּקְדָּשׁ", "הִתְקִין", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי", "שֶׁיְּהֵא", "יוֹם", "הֶנֶף", "כּוּלּוֹ", "אָסוּר.", "אִין", "תֵּימַר", "אִיסּוּרוֹ", "דְּבַר", "תּוֹרָה", "נִיחָא", "אִין", "תֵּימַר", "אִיסּוּרוֹ", "מִדִּבְרֵיהֶן", "יֵשׁ", "תַּקָּנָה", "אַחַר", "הַתַּקָּנָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "מִפְּנֵי", "הָרְחוֹקִין."]

abbrev permittedOnDay (templeStands omerOffered : Bool) := templeStands && omerOffered
abbrev enactmentJustified (fromTorah distant : Bool) := fromTorah || distant

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 5).take 4 = ["רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 29).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 4).take 9 = ["הִתְקִין", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי", "שֶׁיְּהֵא", "יוֹם", "הֶנֶף", "כּוּלּוֹ"]) ∧
    (permittedOnDay false o = false ∧ permittedOnDay true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 24).take 3 = ["יֵשׁ", "תַּקָּנָה", "אַחַר"]) ∧
    (enactmentJustified false d = d ∧ enactmentJustified true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DayOfWavingForbidden
