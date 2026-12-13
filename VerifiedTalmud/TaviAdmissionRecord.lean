import VerifiedTalmud.Catalog
/-! 5:6:3. EVIDENCE Distinguish the personal admission from proof by witnesses in court. Model necessary conditions only. -/
namespace Talmud.TaviAdmissionRecord
open Catalog

def account : List String := ["מַעֲשֶׂה", "בְּרַבָּן", "גַּמְלִיאֵל", "שֶׁהִפִּיל", "שֶׁן", "טַבִּי", "עַבְדּוֹ.", "אָתָא", "גַבֵּי", "רִבִּי", "יְהוֹשֻׁעַ.", "אָמַר", "לֵיהּ.", "טַבִּי", "עַבְדִּי", "מָצָאתִי", "עִילָּה", "לְשַׁחְרְרוֹ.", "אָמַר.", "לֵית", "בְּיָדָךְ.", "וְאֵין", "קְנָסוֹת", "אֶלָּא", "בְעֵדִים", "וּבְבֵית", "דִּין."]

def identify (s : String) : Option Person :=
  if s = "גַּמְלִיאֵל" then some «rabban-gamliel» else if s = "טַבִּי" then some «tavi» else
  if s = "יְהוֹשֻׁעַ." then some «rabbi-yehoshua-b-hananyah» else none

theorem speakers :
    account.filterMap identify = [«rabban-gamliel»,«tavi»,«rabbi-yehoshua-b-hananyah»,«tavi»] ∧
    (account.filterMap identify).count «tavi» = 2 := by decide

def requirement (judge : Person) (witness court : Prop) := judge = «rabbi-yehoshua-b-hananyah» → witness ∧ court

theorem missing (w c : Prop) :
    ¬requirement «rabbi-yehoshua-b-hananyah» w c ↔ ¬w ∨ ¬c := by
  classical
  simp [requirement]; grind

end Talmud.TaviAdmissionRecord
