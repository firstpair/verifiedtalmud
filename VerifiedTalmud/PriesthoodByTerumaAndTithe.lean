import VerifiedTalmud.Catalog
/-! 26a:1–3. The first flag marks an offhand remark, the second that he speaks about his own status. Rabbi Ḥiyya’s story ends with Rabbi raising him to the priesthood on his word. The first flag marks receiving teruma or first tithe, the second that the share was distributed in court, where non-priests may also receive. Rabbi Shimon ben Elazar is written ר"ש בן אלעזר. -/
namespace Talmud.PriesthoodByTerumaAndTithe
open Catalog

def paragraph1 : List String := ["במסיח", "לפי", "תומו", "כי", "הא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מעשה", "באדם", "אחד", "שהיה", "מסיח", "לפי", "תומו", "ואמר", "זכורני", "כשאני", "תינוק", "ומורכב", "על", "כתיפו", "של", "אבא", "והוציאוני", "מבית", "הספר", "והפשיטוני", "את", "כותנתי", "והטבילוני", "לאכול", "בתרומה", "לערב"]
def paragraph2 : List String := ["ור'", "חייא", "מסיים", "בה", "וחבירי", "בדילין", "ממני", "והיו", "קורין", "אותי", "יוחנן", "אוכל", "חלות", "והעלהו", "רבי", "לכהונה", "על", "פיו"]
def paragraph3 : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "כשם", "שתרומה", "חזקה", "לכהונה", "כך", "מעשר", "ראשון", "חזקה", "לכהונה", "והחולק", "בבית", "דין", "אינה", "חזקה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev trustedOffhand (offhand interested : Bool) := offhand || !interested
abbrev establishesPriesthood (receivesTeruma inCourt : Bool) := receivesTeruma && !inCourt

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 36).take 2 = ["ור'", "חייא"]) else
  if p = «rabi» then decide ((words.drop 49).take 2 = ["והעלהו", "רבי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 55).take 4 = ["ר\"ש", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 49).take 5 = ["והעלהו", "רבי", "לכהונה", "על", "פיו"]) ∧
    (trustedOffhand true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 68).take 5 = ["והחולק", "בבית", "דין", "אינה", "חזקה"]) ∧
    (establishesPriesthood t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PriesthoodByTerumaAndTithe
