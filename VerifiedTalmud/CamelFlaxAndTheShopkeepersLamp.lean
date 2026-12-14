import VerifiedTalmud.Catalog
/-! 22a:9–10. The first flag marks a lamp left outside the shop, the second a Hanukkah lamp, which Rabbi Yehuda says may be placed outside. The first flag is the view that fire is like one’s arrows, the second a camel that itself carried the burning flax across the whole building. On the property view the owner is liable only in the second case. -/
namespace Talmud.CamelFlaxAndTheShopkeepersLamp
open Catalog

def paragraph9 : List String := ["תא", "שמע", "גמל", "טעון", "פשתן", "ועבר", "ברשות", "הרבים", "נכנסה", "פשתנו", "לתוך", "החנות", "ודלקו", "בנרו", "של", "חנווני", "והדליק", "את", "הבירה", "בעל", "גמל", "חייב", "הניח", "חנווני", "נרו", "מבחוץ", "חנווני", "חייב", "רבי", "יהודה", "אומר", "בנר", "חנוכה", "פטור"]
def paragraph10 : List String := ["בשלמא", "למ\"ד", "אשו", "משום", "חציו", "חציו", "דגמל", "הוא", "אלא", "למ\"ד", "משום", "ממונו", "האי", "אש", "לאו", "ממונא", "דבעל", "גמל", "הוא", "אמר", "לך", "ריש", "לקיש", "הכא", "במאי", "עסקינן", "במסכסכת", "כל", "הבירה", "כולה"]

def words : List String := paragraph9 ++ paragraph10
abbrev shopkeeperLiable (lampOutside hanukkah : Bool) : Bool := lampOutside && !hanukkah
abbrev camelOwnerLiable (fireAsArrows camelSpreadIt : Bool) : Bool := fireAsArrows || camelSpreadIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 4 = ["רבי", "יהודה", "אומר", "בנר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 53).take 4 = ["אמר", "לך", "ריש", "לקיש"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 6 = ["הניח", "חנווני", "נרו", "מבחוץ", "חנווני", "חייב"]) ∧
    (shopkeeperLiable true false = true ∧ shopkeeperLiable true true = false ∧ shopkeeperLiable false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 60).take 4 = ["במסכסכת", "כל", "הבירה", "כולה"]) ∧
    (camelOwnerLiable false true = true ∧ camelOwnerLiable false false = false ∧ camelOwnerLiable true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CamelFlaxAndTheShopkeepersLamp
