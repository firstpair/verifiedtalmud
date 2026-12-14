import VerifiedTalmud.Catalog
/-! 4:4:1–2. The first flag selects Rebbi Jehudah’s view (false gives the first tanna, who forbids it); the second marks cutting it in the flame. Rebbi Jehudah is the Tanna Rabbi Yehuda bar Il’ai. The first flag marks opening on the holiday, the second that they were made before it. Opening completes a vessel, so it is forbidden on the holiday wherever they were made. -/
namespace Talmud.WickCutInTheFireAndClosedPans
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "פּוֹתְחִין", "אֶת", "הַנֵּר", "מִפְּנֵי", "שֶׁהוּא", "עוֹשֶׂה", "כֶלִי", "וְאֵין", "עוֹשִׂין", "פֶּיחָמִין", "וְאֵין", "חוֹתְכִין", "אֶת", "הַפְּתִילָה", "לִשְׁנָיִם.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "חוֹתְכָהּ", "בָּאוּר", "לִשְׁתֵּי", "נֵירוֹת:"]
def paragraph2 : List String := ["הלכה:", "תַּנִּי.", "לָפַּסִּים", "סְתוּמוֹת.", "עֲשָׂאָן", "מֵעֶרֶב", "יוֹם", "טוֹב.", "לֹא", "יִפְתַּחֵם", "בְּיוֹם", "טוֹב.", "מִפְּנֵי", "שֶׁהוּא", "כְּמַכְשִׁיר", "כֶּלִי", "בְּיוֹם", "טוֹב."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCutWick (yehudaView inFire : Bool) := yehudaView && inFire
abbrev mayOpenPans (onHoliday madeBefore : Bool) := !onHoliday || (madeBefore && !onHoliday)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "חוֹתְכָהּ"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 7 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "חוֹתְכָהּ", "בָּאוּר", "לִשְׁתֵּי", "נֵירוֹת:"]) ∧
    (mayCutWick true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 4 = ["לֹא", "יִפְתַּחֵם", "בְּיוֹם", "טוֹב."]) ∧
    (mayOpenPans true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WickCutInTheFireAndClosedPans
